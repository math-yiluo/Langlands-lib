# Commuting tangent summands of a reductive group

`Lie.centralDerivedSum` proves `Lie.CentralDerivedSumStatement`. It constructs
the equivalence from the actual inclusions, so that the Killing form restricted
to a factor can be read on that factor's given tangent space.

## Differentiating the two isogenies

For an isogeny $q$ between affine groups over a characteristic-zero field with
smooth target, the kernel is finite by pullback. Cartier's theorem makes the
kernel smooth. `FpqcHomDescent.smooth_of_smooth_kernel` then makes $q$ smooth,
so its source is smooth and the differential is surjective. The source and
target Lie algebras have equal finite dimension by `finrank_kernel_eq_of_isogeny`.
This proves `targetMapLinear_bijective_of_isogeny` for the specified differential.

Apply this result to the given simply connected covering $p$ and to
multiplication $m:Z\times D\to G$ of the full center and derived group. For
the latter map, `centralIsogeny_center_derived` starts from the surjectivity of
multiplication with a central torus (`reductiveCentralTorusSurjectivity`). That
torus factors through $Z$, so enlarging the first factor preserves surjectivity.
The kernel is finite by the finite center of the semisimple group $D$ and the
kernel projection theorem for commuting multiplication. The finite-kernel
criterion for surjective multiplication of closed commuting subgroups gives
the central isogeny.

## Coordinates and brackets

On the binary product, the two projections give a bijection of Lie kernels
with the pair of Lie kernels. Indeed the inverse on dual-number points lands
in the kernel because reduction commutes with both projections. The
multiplication formula on dual-number points shows that $dm$ is the sum of
the differentials of the inclusions in these coordinates. Lift $x$ and $y$
from the two summands with zero complementary coordinates. Their bracket
projects to zero in both coordinates, hence vanishes. Applying $dm$ proves
commutation in the ambient Lie algebra.

For $\prod_i C_i$, the projections are jointly injective on dual-number points.
The projection to $C_i$ of the sum of the tangent inclusions is the $i$th
coordinate, since all other terms project to zero. Thus the sum is bijective
and linear. For distinct factors every projection kills at least one argument
of the bracket, so the bracket vanishes here as well.

Finally compose the finite sum equivalence with $dp$, keep the center
coordinate unchanged and apply the binary sum equivalence. Linearity and
functoriality give the stated formula. Each factor inclusion admits a left
inverse on tangent spaces, $dp$ is bijective and $d:D\to G$ is a closed
inclusion, giving individual injectivity. Preservation of brackets transports
the two commutation calculations to $G$.
