# Computing the identity contribution

`sl2IdentityOrbit` proves `SL2IdentityOrbitStatement` in
`Langlands.Stabilization.Geometric.SL2IdentityOrbit`. Fix a number field
$F$ and write $W$ for `sl2DiagonalWeyl F` and $X$ for
`SplitIdentity.pair W`.

## The rational Weyl order

The third clause of `sl2GeometricFactor` (in
`Langlands.Stabilization.Geometric.SL2GeometricFactorProof`) gives
`sl2WeylOrder F = 2`. By the definition of the relative index,
`sl2WeylOrder F` is the cardinality of the quotient of the normalizer
of `sl2Diagonal F` by the torus, which is $W$. So $|W| = 2$. Since this
cardinality is nonzero, $W$ is finite (`Nat.finite_of_card_ne_zero`).
This supplies the `Finite` instance that the remaining clauses use.

## The two multiplicities

The private lemma `orbit_one` shows that for any finite group the
orbit of the marked point of `SplitIdentity.singleton` has exactly one
element. The action is trivial on a one-point space, so the marked point
lies in its orbit and every element of the orbit equals it.

* `X.Left` is the product of the orbits of `X.outer`, the singleton
  action of the trivial group, and `X.prime.levis`, the singleton action
  of $W$. By `Nat.card_prod` its cardinality is $1\cdot 1 = 1$.
* `X.Right` is the product of the orbits of `X.ambient.levis`,
  `X.ambient.relative` and `X.extensions`, each a singleton action of
  $W$. Its cardinality is $1\cdot(1\cdot 1) = 1$.

## The Weyl ratio

`X.ambient.project` is the stabilizer isomorphism
`SplitIdentity.stabilizer W`, viewed as a homomorphism. The private
lemma `ker_one` shows that the kernel of the homomorphism underlying a
group isomorphism has one element, by injectivity. The acting group of
`X.ambient.levis` is $W$, of order $2$. Substituting into
`LeviWeylAction.ratio` gives
$$
\frac{|\ker|}{|W|} = \frac{1}{2}.
$$
The datum `X.prime` is the same `SplitIdentity.weyl W`, so it has the
same ratio.

## The three coefficients

In `SplitIdentity.pair` the kernel ratio and both centre orders are
$1$.

* `groupCoefficient` is $1/1/|\mathrm{PUnit}| = 1$, since the acting
  group of `X.outer` is the one-point type.
* `leviCoefficient` is $1/1/|\ker(\text{restrict})| = 1$, since
  `X.restrict` is the inverse of the stabilizer isomorphism and
  `ker_one` applies again.
* `extensionCoefficient` is $1/1 = 1$.

Hence `leftWeight` $= 1\cdot\tfrac12 = \tfrac12$ and `rightWeight`
$= \tfrac12\cdot 1\cdot 1 = \tfrac12$.

## The sums and the identity summand

The private lemma `sum_one` evaluates a finite sum of a constant over
a type with one element as that constant (`finsum_eq_single`). For
every $z\in\mathbb{C}$ the sum over `X.Left` of `leftWeight * z` is
therefore $z/2$. The sum over `X.Right` of `rightWeight * z` is also
$z/2$. Subtracting the identity contribution `X.ambient.ratio * z`
$= z/2$ leaves $0$ (`sub_self`), so removing the identity summand
empties this orbit.
