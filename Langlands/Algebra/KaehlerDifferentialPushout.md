# Relative differentials on a pushout of algebras

Let `P` be the pushout of two commutative algebras `A` and `B` over `R`.
The relative projection from `Ω[P/R]` to `Ω[P/B]` changes the base to `B`.
Its section is the pullback of the differentials of `A`, extended to a
`P`-linear map using the Kähler differential base-change equivalence. The
other projection and section exchange `A` and `B`.

The two composites on matching factors fix the derivatives of the generating
algebra. The composites across factors are zero because a derivation vanishes
on its base algebra. The sum of the two section–projection composites fixes
the derivatives of both factors. The Leibniz rule makes it the identity on
all differentials of the pushout. This proves `kaehlerPushoutEquiv` and the
base-ring linear expression `kaehlerPushoutTensorEquiv` on the two extended
modules. It is the affine splitting of relative differentials on a product
used in the de Rham Künneth formula. [Stacks Project, Tag 01V1](https://stacks.math.columbia.edu/tag/01V1)

On the derivative of a product of two factor elements, the tensor expression
is the pair consisting of the derivative in the first factor tensored with
the second element and the first element tensored with the derivative in the
second factor.
