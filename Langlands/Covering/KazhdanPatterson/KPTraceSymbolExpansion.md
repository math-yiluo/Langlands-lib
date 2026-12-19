# The center-degree expansion on tame regular cells

Fix a trace place of rank $R=r+1$ with normalized integral split data. Suppose $n$ is prime to the residue characteristic and $|n|_F=1$. Choose a uniformizer $u$. Write $d=\gcd(n,R(2c+1)-1)$ and $V$ for `sectionVolume`. For a strict weight $w$, let $(f_w,\tilde f_w)$ be `sectionPair` at the diagonal of the powers of $u$ specified by $w$. Write $S(M,w)$ for `kpCellCharacterSum`.

`KPTracePlace.symbolExpansion` proves `SymbolExpansionStatement`. The common scalar $\texttt{factor}\cdot V=V/d$ is nonzero. For any admissible ordinary representation $\pi$ and any genuine trace term $a$ one has

$$
\texttt{factor}\cdot\operatorname{tr}\pi(f_w)=\frac Vd S(M_\pi,w),\qquad
\operatorname{tr}a(\tilde f_w)=\frac Vd S(M_a,w).
$$

Here $M_\pi$ is `kpCellExponents`. The multiset $M_a$ in `symbolExponents` adds the section cell exponents for the twists by $\varepsilon(H(u,\det(\operatorname{pr}x)))^j$, for $0\le j<d$, retaining all multiplicities.

## Derivation

On the support of the section test before the determinant restriction, the projected determinant is an $n$th power times a unit. This follows from the double coset description and integrality of the level. The tame symbol is trivial on pairs of units. If the pairing of the unit with $u$ also equals one, skew symmetry and the uniformizer decomposition make the unit orthogonal to all of $F^\times$. Nondegeneracy modulo powers then makes it an $n$th power. Thus on this support the projected determinant is an $n$th power precisely when the indicated character is one.

A finite geometric sum gives the restriction as the average of $n$ twists, with the extra inverse kernel cardinality in `powerCut`. Apply the distribution and use `symbolPeriod` to shorten this average to $d$ terms. In `kpSectionCell_expansion` each trace carries a kernel cardinality which cancels the inverse. The volume identity for the split level gives $V$, and additivity of the character sum gives the multiset formula. On the ordinary side use `sectionExpansion` and the tame value of the lift constant.
