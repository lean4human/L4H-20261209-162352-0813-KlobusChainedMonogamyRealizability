import Mathlib

open scoped BigOperators
open Finset

/-- The outcomes `false` and `true` represent `-1` and `+1`, respectively. -/
def ChainedMonogamy.sign (b : Bool) : ℝ := if b then 1 else -1

/-- At each setting pair `(A_i, B_j)` with `i, j < M`, the function of the outcomes
`(a, b, e)` is a probability distribution. -/
def ChainedMonogamy.IsBox (M : ℕ) (p : ℕ → ℕ → Bool → Bool → Bool → ℝ) : Prop :=
  ∀ i < M, ∀ j < M, (∀ a b e, 0 ≤ p i j a b e) ∧ ∑ a, ∑ b, ∑ e, p i j a b e = 1

/-- The class `𝒫` of the paper: every one-party and three-party expectation value vanishes. -/
def ChainedMonogamy.OddMomentsVanish (M : ℕ) (p : ℕ → ℕ → Bool → Bool → Bool → ℝ) : Prop :=
  ∀ i < M, ∀ j < M,
    (∑ a, ∑ b, ∑ e, ChainedMonogamy.sign a * p i j a b e = 0) ∧
    (∑ a, ∑ b, ∑ e, ChainedMonogamy.sign b * p i j a b e = 0) ∧
    (∑ a, ∑ b, ∑ e, ChainedMonogamy.sign e * p i j a b e = 0) ∧
    (∑ a, ∑ b, ∑ e,
      ChainedMonogamy.sign a * ChainedMonogamy.sign b * ChainedMonogamy.sign e * p i j a b e = 0)

/-- `⟨A_i B_j⟩`. -/
def ChainedMonogamy.corrAB (p : ℕ → ℕ → Bool → Bool → Bool → ℝ) (i j : ℕ) : ℝ :=
  ∑ a, ∑ b, ∑ e, ChainedMonogamy.sign a * ChainedMonogamy.sign b * p i j a b e

/-- `⟨A_i E⟩_{B_j}`. -/
def ChainedMonogamy.corrAE (p : ℕ → ℕ → Bool → Bool → Bool → ℝ) (i j : ℕ) : ℝ :=
  ∑ a, ∑ b, ∑ e, ChainedMonogamy.sign a * ChainedMonogamy.sign e * p i j a b e

/-- `⟨B_j E⟩_{A_i}`. -/
def ChainedMonogamy.corrBE (p : ℕ → ℕ → Bool → Bool → Bool → ℝ) (i j : ℕ) : ℝ :=
  ∑ a, ∑ b, ∑ e, ChainedMonogamy.sign b * ChainedMonogamy.sign e * p i j a b e

/-- `R_M = I^M_{AB} + 2⟨B_0 E⟩` with `I^M_{AB} = Σ_k (⟨A_k B_k⟩ + ⟨A_{k+1} B_k⟩)` and
`A_M = -A_0`. -/
def ChainedMonogamy.chainR (M : ℕ) (p : ℕ → ℕ → Bool → Bool → Bool → ℝ) : ℝ :=
  ∑ k ∈ range M, ChainedMonogamy.corrAB p k k + ∑ k ∈ range (M - 1), ChainedMonogamy.corrAB p (k + 1) k -
    ChainedMonogamy.corrAB p 0 (M - 1) + 2 * ChainedMonogamy.corrBE p 0 0

/-- The inequalities in Eq. (45), one for each choice of the signs `a_i, b_i, c ∈ {0, 1}`. -/
def ChainedMonogamy.ElPrat (M : ℕ) (Δ : ℝ) (xA yA xB yB : ℕ → ℝ) : Prop :=
  ∀ (a b : ℕ → Fin 2) (c : Fin 2),
    Δ ≤ ∑ i ∈ Icc 1 (M - 1), (-1 : ℝ) ^ (a i : ℕ) * (xA i - yB i) +
      ∑ i ∈ Icc 1 (M - 2), (-1 : ℝ) ^ (b i : ℕ) * (xB (i + 1) - yA i) +
        (-1 : ℝ) ^ (c : ℕ) * (yA (M - 1) + yB 0) + xB 1 + xB 0

/-- The listed coordinates are correlators, so they lie in `[-1, 1]`. -/
def ChainedMonogamy.CoordinateBounds (M : ℕ) (xA yA xB yB : ℕ → ℝ) : Prop :=
  (∀ i ∈ Icc 1 (M - 1), |xA i| ≤ 1 ∧ |yA i| ≤ 1 ∧ |xB i| ≤ 1 ∧ |yB i| ≤ 1) ∧
    |xB 0| ≤ 1 ∧ |yB 0| ≤ 1

/-- The box realizes the coordinates `x_A^i = ⟨B_i E⟩_{A_i}`, `y_A^i = ⟨B_i E⟩_{A_{i+1}}`,
`x_B^i = ⟨A_i E⟩_{B_{i-1}}`, `y_B^i = ⟨A_i E⟩_{B_i}`, `x_B^0 = ⟨A_0 E⟩_{B_0}` and
`y_B^0 = ⟨A_0 E⟩_{B_{M-1}}`, with the setting `A_M = -A_0` read as `A_0`. -/
def ChainedMonogamy.Realizes (M : ℕ) (p : ℕ → ℕ → Bool → Bool → Bool → ℝ)
    (xA yA xB yB : ℕ → ℝ) : Prop :=
  (∀ i ∈ Icc 1 (M - 1), ChainedMonogamy.corrBE p i i = xA i ∧
    ChainedMonogamy.corrAE p i (i - 1) = xB i ∧ ChainedMonogamy.corrAE p i i = yB i) ∧
  (∀ i ∈ Icc 1 (M - 2), ChainedMonogamy.corrBE p (i + 1) i = yA i) ∧
  ChainedMonogamy.corrBE p 0 (M - 1) = yA (M - 1) ∧
  ChainedMonogamy.corrAE p 0 0 = xB 0 ∧ ChainedMonogamy.corrAE p 0 (M - 1) = yB 0

/-- The conjecture of Kłobus, Oszmaniec, Augusiak and Grudka (arXiv:1408.1223v2, §5, p. 10).
Every bounded coordinate vector satisfying Eq. (45) is realized by a box of the class `𝒫`
with a common `⟨B_0 E⟩_{A_i}` and `R_M = 2M + Δ`. -/
def wishpool_target_prop : Prop :=
  ∀ M : ℕ, 3 ≤ M → ∀ Δ : ℝ, 0 ≤ Δ → Δ ≤ 2 → ∀ xA yA xB yB : ℕ → ℝ,
    ChainedMonogamy.CoordinateBounds M xA yA xB yB → ChainedMonogamy.ElPrat M Δ xA yA xB yB →
      ∃ p, ChainedMonogamy.IsBox M p ∧ ChainedMonogamy.OddMomentsVanish M p ∧
        (∀ i < M, ChainedMonogamy.corrBE p i 0 = ChainedMonogamy.corrBE p 0 0) ∧
        ChainedMonogamy.chainR M p = 2 * M + Δ ∧ ChainedMonogamy.Realizes M p xA yA xB yB
