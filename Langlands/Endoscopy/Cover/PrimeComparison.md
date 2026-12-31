# Comparison in splitting coordinates

Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2,
§§4.2–4.5, especially (4.2.1), Lemma 4.3.1, Proposition 4.5.1 and Remark
4.5.2, motivates the following calculation for a quasi-split group over a
nonarchimedean local field of characteristic zero. Fix the Weil transfer
data for the inverse datum. Write $f$ for `classicalPrime` with the Weyl
discriminant omitted.

Take a double extension $C$ of $H(F)$ with a genuine character $\psi$ and
an auxiliary extension $P$ with character $\nu$ restricting to
$\lambda_1^{-1}$ on its kernel. For a common scalar $\varepsilon$ and
projections $p_C,p_P$, define `coverPrime` and `auxiliaryPrime` by
$$
 X(y,\delta)=\varepsilon f(p_C(y),\delta)/\psi(y),\qquad
 L_1(b,\delta)=\varepsilon f(p_P(b),\delta)\nu(b).
$$
These are formulas in splitting coordinates. The hypotheses supply the
characters. Constructing them from parameters, realizing $X$ by the root
cover formula and identifying the twist for a particular z-pair require
additional results.

`PrimeComparisonStatement` asserts that $\mu_1(y,b)=\psi(y)\nu(b)$ has
the two prescribed restrictions. The function $X$ is both genuine and
anti-genuine on the double cover, and $L_1$ transforms by
$\lambda_1^{-1}$. On every compatible pair of lifts,
$$
 L_1(b,\delta)=X(y,\delta)\mu_1(y,b).
$$
Thus the right side is independent of $y$, and this identity for all lifts
determines $X$ uniquely. The calculation allows pinning normalization
$\varepsilon=1$ and a common Whittaker scalar.

For an admissible choice at a strongly regular $\delta$, take any geometric
conjugator from $\delta'$ to $\delta$. Use the choice's torus and image point
as reference. The class from $\delta$ to $\delta'$ is measured by
`IsStableDisplacement` in that order. The dual point is the fixed restriction
of `c.sT⁻¹` since the choice belongs to the inverse datum. There is a unique
pairing value $v$, and $f,X,L_1$ all acquire the multiplier $v$ on passing
from $\delta$ to $\delta'$ above this endoscopic point.
