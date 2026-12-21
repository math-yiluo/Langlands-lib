# The centralizer of a regular norm-one matrix

The proof of [the geometric comparison](SchemeStatement.md) works directly
with the [scheme embedding](Scheme.md) and the
[matrix commutant](Regular.md). Write $i$ for `schemeEmbed d` and $T$ for its
domain.

## Commutation on every test

Let $z=a+b\eta$ be a rational norm-one unit with $b\ne0$. On any relative
test scheme $X$, let $R=\Gamma(X,\mathcal O_X)$ and $f$ be its structure map
on coefficients. The restriction of the image section has matrix
`embed (f d) (mapTorus f d z)` by `pointsEquiv_rationalSection`. The
coefficient $f(b)$ is a unit in $R$, since $b$ is a unit in $F$.

`range_schemeEmbed` takes a point of the centralizer on $X$ and applies the
multiplicative equivalence `SpecialLinear.pointsEquiv` to its commutation
equation. The $\mathrm{SL}_2(R)$ clause of `RegularStatement` gives a unique
norm-one unit over $R$ whose matrix is this point's matrix. The inverse of
`schemePointsEquiv` gives a preimage on $X$ by `pointsEquiv_schemeEmbed`.
The reverse inclusion follows from commutativity of $T$ by
`range_eq_pointCentralizer`. This proves equality of subgroup functors with
no restriction on nilpotents or on the affineness of $X$.

## Closedness and maximality

`exists_regular_torus_point` takes

$$
 w=\frac{1+d}{1-d}+\frac{2}{1-d}\eta.
$$

The denominator is nonzero because $1$ is a square and $d$ is not.
The identity $(1+d)^2-4d=(1-d)^2$ gives norm one, so the conjugate
provides the inverse. Characteristic zero ensures the second coordinate is
nonzero.

Use the centralizer equality for this $w$. By `mono_schemeEmbed` the map
$i$ represents the centralizer functor. Affineness makes $\mathrm{SL}_2$
separated, so `pointCentralizer_isClosedRepresentable` gives a closed
representative. `SubgroupFunctor.IsRepresentedBy.isClosedSubgroup` transfers
closedness to $i$.

A point of the centralizer of the entire torus commutes in particular with
the pullback of the image of $w$. Thus it belongs to the range of $i$.
Commutativity gives the converse by `range_le_torusCentralizer`. The
quadratic extension is a finite separable field extension by nonsquareness
and characteristic zero. `WeilGm.normOne_isTorus_of_finite_separable` and
`isMaximalTorus_of_torusCentralizer_eq` now give maximality.
`WeilGm.normOneAnisotropy` gives split rank zero over $F$.
