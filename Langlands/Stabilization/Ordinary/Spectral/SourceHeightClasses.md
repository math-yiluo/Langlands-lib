# Two height charts for ordinary source classes

Arthur, *A stable trace formula III*, §4, proof of Lemma 4.3,
pp. 56–57, considers local coefficients as functions of the height.
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.1.7, p. 951, (1) and (3), use rapid decrease of sliced
coefficients. The central averages in VIII.2.2, pp. 957–958, also
require control of support along central translates. This module
transports both conditions for the identity twist.

Let $M$ be a local source space. Its almost compact orbital classes
can be formed using either the logarithmic image $D$ in `sourceChart`
or the valuation lattice $L$ in `ordinarySourceChart`. Write $e:D\to L$
for `ordinaryLogEquiv`. Both charts have the same compact quotient.

`ordinaryClassEquiv` is a complex linear equivalence from the first
almost compact quotient to the second. It is induced by the identity
on test functions. Indeed, `ordinarySourceChart_orbital` identifies
each normalized regular orbital integral, hence the joint kernels
correspond under `ordinaryTestEquiv`. On representatives one obtains
the equality of regular evaluations and compatibility with inclusion
of compact classes. The equality of slices `ordinaryChart_slice`
gives
$$
  (\operatorname{ordinaryClassEquiv}(a))_{e(x)} = a_x.
$$
Consequently for any linear form $T$ on compact classes the new
coefficient at $y$ is $T(a_{e^{-1}(y)})$. Applying
`ordinaryLogEquiv_rapid` identifies membership in `rapidCharacters`
with rapid decay of the original coefficient. By `rapid_iff_linear`
the two Schwartz conditions agree for every family of forms.

## Central periods

For any subgroup $Z$ of the rational points, the linear parts of
the two charts agree under $e$ because both origins are zero.
Thus $e(x)$ and $e(y)$ differ by a height of an element of $Z$
exactly when $x$ and $y$ do. `ordinaryLogEquiv_projection` proves
this for the actual subgroup of periods, retaining any torsion in
the quotient. For each such coset the same compact test works in
both descriptions of `cosetTests`. Passing to their images in the
orbital quotients gives `ordinaryClassEquiv_coset`.

It follows that `ordinaryClassEquiv_periodizable` characterizes
membership in `periodizableClasses` by two conditions on the original
class. It admits an almost compact representative agreeing with a
compact test separately on every coset, and it is Schwartz for the
forms from the specified family satisfying the given translation
law. The translation law involves only the common compact quotient.
The comparison does not assert that a particular theta class has
these properties.
