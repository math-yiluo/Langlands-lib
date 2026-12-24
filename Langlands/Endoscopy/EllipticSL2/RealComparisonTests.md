# Smooth tests for the real elliptic cover and the auxiliary extension

Take $E=\mathbb R[\sqrt d]$ for a real nonsquare $d$, the norm-one torus $T$
and $h(y)=y/\bar y$. This is the elliptic example in Kaletha, *Lectures on
the Stable Trace Formula with Emphasis on SL₂*, Example 3.37. The two
realizations below specialize the comparison with an auxiliary extension in
Kaletha, *Covers of reductive groups and functoriality*, Proposition 4.5.1
and Remark 4.5.2. The smoothness and inversion calculations are direct.

* `realGenuineTests` consists of genuine functions on `rootCover` whose
  restrictions to the two sheets of `rootSplit` belong to `torusTests`.
  In these coordinates `realGenuineTestsEquiv` sends $g$ to
  $F(z,a)=a g(z)$ for $a=\pm 1$. Each restriction is smooth if $g$ is,
  and one recovers $g$ on the positive sheet. Bijectivity uses the genuine
  function equivalence `genuineEquiv`.
* `realAuxiliaryTests` consists of functions in `smoothUnits` transforming
  under real scalar multiplication by the inverse of `lambdaOne`.
  Their support is compact modulo scalars in the sense that a compact set
  contains representatives for all scalar orbits meeting the support.
  Indeed `exists_compact_scalarRepresentatives` supplies them for all of
  $E^\times$ at once.

For a character $\rho:E^\times\to\mathbb C^\times$ with smooth complex
values, `realAuxiliaryTestsEquiv` sends $g$ to $A(y)=g(h(y))\rho(y)$.
A smooth representative of $\rho$ in plane coordinates has no zeros in the
unit domain, since every such point is the coordinate pair of a unit.
Multiplication and division by that representative preserve smoothness.
Consequently `smoothUnits_hilbertMap_iff` gives smoothness in both directions
of the algebraic equivalence `auxiliaryLift`.

`realTestComparison` composes the inverse of the genuine lift with the
auxiliary lift. On each pair $(y,p)$ with $h(y)$ the projection of $p$,
`realTestComparison_apply` gives $A(y)=F(p)\mu(y,p)$ for `auxiliaryMu`.
Inversion preserves the sheet sign, whose square is one. The equation
$F(p^{-1})=F(p)$ therefore amounts to $g(z^{-1})=g(z)$. On the auxiliary
side it becomes
$$A(y^{-1})\rho(y)^2=A(y).$$
Here $\rho(y^{-1})=\rho(y)^{-1}$ cancels one factor, and surjectivity of
$h$ recovers the condition at every $z$.
