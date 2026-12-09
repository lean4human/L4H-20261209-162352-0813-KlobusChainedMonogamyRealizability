# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kłobus–Oszmaniec–Augusiak–Grudka conjecture on correlator realizability for chained Bell monogamy

## Original statement

    Let $M\ge3$ be an integer and $\Delta\in[0,2]$. Take $4M-2$ real numbers consisting of the four coordinates for each $1\le i\le M-1$, namely $x_A^i,y_A^i,x_B^i,y_B^i$, and the two coordinates $x_B^0,y_B^0$, each in $[-1,1]$. Suppose the following inequality holds for every independent choice of $a_i,b_i,c\in\{0,1\}$ in the indicated ranges.
    
    $$\sum_{i=1}^{M-1}(-1)^{a_i}(x_A^i-y_B^i)+\sum_{i=1}^{M-2}(-1)^{b_i}(x_B^{i+1}-y_A^i)+(-1)^c(y_A^{M-1}+y_B^0)+x_B^1+x_B^0\ge\Delta$$
    
    Show that there is a box $p$ realizing these coordinates. At each setting pair $(A_i,B_j)$, $0\le i,j<M$, the box gives a probability distribution on outcomes $(a,b,e)\in\{-1,+1\}^3$, with a single setting $E$ for Eve. All one-party and three-party expectations vanish at every setting pair, and $\langle B_0E\rangle_{A_i}=t$ has the same value for every $i$. For $1\le i\le M-1$, the box realizes
    
    $$x_A^i=\langle B_iE\rangle_{A_i},\quad y_A^i=\langle B_iE\rangle_{A_{i+1}},\quad x_B^i=\langle A_iE\rangle_{B_{i-1}},\quad y_B^i=\langle A_iE\rangle_{B_i}$$
    
    The two remaining coordinates satisfy
    
    $$x_B^0=\langle A_0E\rangle_{B_0},\qquad y_B^0=\langle A_0E\rangle_{B_{M-1}}$$
    
    The box also satisfies
    
    $$R_M(p)=I^M_{AB}(p)+2t=2M+\Delta,\qquad I^M_{AB}(p)=\sum_{k=0}^{M-1}\bigl(\langle A_kB_k\rangle_E+\langle A_{k+1}B_k\rangle_E\bigr)$$

## Source or original work

    Waldemar Kłobus, Michał Oszmaniec, Remigiusz Augusiak and Andrzej Grudka. Communication strength of correlations violating monogamy relations. Foundations of Physics 46 (2016), 620–634. DOI 10.1007/s10701-015-9983-5. arXiv:1408.1223v2 (13 December 2015). §5, printed and PDF p. 10, the conjecture immediately after Eq. (45). The chain and admissible boxes are defined on pp. 8–9 by Eq. (34) and the paragraph after Eqs. (36)–(38). The coordinates are given by Eqs. (40)–(43), p. 9. The restriction to vanishing one-party and three-party expectations is given in §3, p. 6, around Eq. (23).

## Definitions and assumptions

    The subscript on a two-party correlator specifies the third party’s measurement setting. For example, $\langle A_iE\rangle_{B_j}=\sum_{a,b,e}ae\,p(a,b,e\mid A_i,B_j)$. The convention $A_M=-A_0$ reverses Alice’s outcome. The last Bell term is $-\langle A_0B_{M-1}\rangle_E$, and $\langle B_{M-1}E\rangle_{A_M}$ equals $\langle B_{M-1}E\rangle_{A_0}$. If $\Delta>0$, the monogamy inequality (35) forces signaling. At $\Delta=0$ the target asks for realization at saturation.
