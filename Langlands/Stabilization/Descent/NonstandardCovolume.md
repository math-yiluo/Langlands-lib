# The covolume factor in nonstandard Levi descent

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
The lattice and modified volume are in VII.4.1 (3), printed p. 796.
The dual map and coefficient are in VII.9.4, pp. 926–927. The comparison
is the numerical step in VII.9.5 (1)–(2), pp. 929–930.

For the real space $\mathcal A_M=\operatorname{Hom}(X^*(M)^{\Gamma_F},\mathbb R)$
use the lattice $\mathcal A_{M,\mathbb Z}=\operatorname{Hom}(X^*(M)^{\Gamma_F},\mathbb Z)$.
With an arbitrary Haar measure on this space, MW use
$\tau'(M)=\tau(M)/\operatorname{covol}(\mathcal A_{M,\mathbb Z})$.
In VII.9.5, after the Tamagawa factors for the matched Levis and the
simply connected covers have been evaluated, the left side of (1) becomes
$\operatorname{covol}(\mathcal A_{M_1,\mathbb Z})/
\operatorname{covol}(\mathcal A_{M_2,\mathbb Z})$.

`NonstandardCovolumeStatement` starts at this lattice comparison. In the
[dual centre model](../../Endoscopy/Nonstandard/DualCenterCoefficient.md)
let $S$ be the omitted simple coroot orbits. For standard Levis in simply
connected semisimple groups, the fundamental weights outside the Levi give
the character basis. The sums over the omitted orbits give its invariant
basis. On the lattices dual to these sums, the matched map takes the first
basis vector for $u$ to $b_u$ times the second. This explains the hypothesis
on the bases in the statement. Realization of these bases for algebraic
groups and the cohomological computation of the Tamagawa factors are
separate from the statement.

Take full discrete lattices $\Lambda_i$ with integral bases $b_i$ indexed
by $S$, and a real continuous linear equivalence $j$ preserving the chosen
Haar measures. Suppose $j(b_1(u))=b_u b_2(u)$ with the positive rational
scales of `D`. For **every** clearing `N` with integer $n>0$ and powers
$m_u=n b_u$, the statement asks for

$$
nj(\Lambda_1)\subseteq\Lambda_2,\qquad
[\Lambda_2:nj(\Lambda_1)]=|\ker\widehat j_n|,\qquad
\frac{\operatorname{covol}_\mu(\Lambda_1)}{\operatorname{covol}_\nu(\Lambda_2)}
=c^{G_1,G_2}_{M_1,M_2}=n^{-|S|}|\ker\widehat j_n|.
$$

The index uses `relIndex` with the smaller subgroup as receiver. The kernel
and the rational coefficient are `N.jHat.ker` and `N.coefficient`. The last
equality in the display is the definition of the coefficient. The desired
identities compare the integral determinant with powers $m_u$ and the real
determinant with entries $b_u$ to the same fixed centre computation. This
module states the comparison without proving it.
