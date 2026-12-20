# Rational Kostant representatives of regular Levi parameters

`RationalKostantStatement` concerns a nonarchimedean local field $F$ and
$K=F^{\mathrm{sep}}$. Let $M/F$ be affine and locally of finite type,
with `GaloisPinningData` on $M_K$ and affine underlying $F$-torus.
The data include a split pinned connected reductive group over $K$,
with its split maximal torus obtained from the indicated inclusion over $F$.
`LeviCoordinates` identifies the whole character lattice and the roots
and coroot forms indexed by $S$ in an ambient based datum $D$.

`RationalKostant.Compatible` requires that ordinary Galois transport
preserves the pinning and acts on the character lattice through the given
unramified quotient $\pi$ by $\rho$. These are the quasi-split unramified
realization hypotheses. For an endoscopic Levi with action
$\rho'(a)=w(a)\rho(a)$ on characters, `twist_iff` spells out the required
compatibility with $\rho'$. The induced toral action first applies the
untwisted change and then precomposes with $w(a)^{-1}$, by
`changePoint_twist`. Its image in a larger Levi quotient agrees with
the untwisted change when $w(a)$ lies in the larger Weyl group, by
`toralOrbit_twist`.

Assume `Ngo.GoodCharacteristic K P.base`, i.e. characteristic zero or
characteristic greater than twice the Levi `Ngo.coxeterBound`. This is
the explicit bound used for the split principal triple and Kostant section.
It is imposed on the field itself, so in characteristic zero there is no
condition on the residue characteristic here. In positive characteristic
the statement leaves open any smaller primes allowed by a comparison
assuming only invertibility of the Weyl group order.
For each `RegularParameter π ρ S` the assertion gives a unique rational
Lie vector $y$ satisfying `RationalKostant.Represents` for every toral
representative $X$ of the parameter. In detail,

* the split `RegularCartan` vector $z$ has coordinates $X$ under the
  lattice identification and invertible root product over $K$,
* the group and Lie equivalences of `KostantChart` are the actual inverse
  base change comparisons. The chart requires adjoint compatibility,
  preservation of both unipotent subgroups and stability of the invariant
  evaluation. The translated Cartan coordinates are specified by
  `changePoint` for each Galois automorphism,
* the image of `GeometricLie.extend K M y` in the chart satisfies
  `IsKostantValue` for $z$. In particular this fixed point supplies the
  rational base point in the Kostant transporter normalization,
* a point $g\in M(K)$ takes the extension of $y$ to the toral differential
  of the original inclusion. Its inverse sends the Cartan vector in
  coefficient coordinates back to that extension.

More explicitly, take $Y=\texttt{GeometricLie.extend}\ K\ M\ y$ as the
fixed point indexing `Transporter` and `GeometricLie.representatives`.
With the chart above the slice assertion is exactly the `IsKostantValue`
premise of `KostantNormalizationStatement`. The geometric conjugator to
the Cartan vector need not itself lie in `Transporter`, since that
vector need not be fixed. The identification of the isotropy group of
$Y$ with torus points is a separate input to the normalization.

This is a field-level construction of the lifts used in Halleck–Dubé,
*The weighted fundamental lemma for non-split groups*, §16.1 and Theorem
17.9 (pp. 149 and 174), using the pinned section in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §§1.1–1.3. The fixed-orbit condition
allows the toral representative to move. The assertion concerns rational
Lie vectors and their geometric conjugacy over the separable closure.
It makes no integrality or orbital integral comparison claim.
