# Compact types in the projected unitary principal series

`VoganLieResolution.centralGenerator` views a central Lie element as an element of the enveloping center. On a split Cartan the value of a Harish-Chandra parameter at such an element equals the infinitesimal character evaluated at that generator. Indeed all adjoint weights and hence the half-sum vanish on that element. Uniqueness of the scalar modulo the mirror Verma ideal gives `parameter_centralGenerator`.

For theta-stable data, the complex Lie algebra of the zero Levi is abelian. `parameter_zero_on_derived` uses the generator calculation in this algebra and evaluates its action on a nonzero vector. The derivative of the inducing character vanishes on directions that are derived in the larger theta-stable Levi. The same follows for the parameter of the inducing representation.

`imaginarySeries_parameter` uses irreducibility, unitarity and inner type to obtain a scalar infinitesimal character on the inducing line. The normalized induction formula gives a parameter on the sum of the split and compact Cartans. Its split restriction is the imaginary projection of the original exponent. The compact restriction satisfies the preceding vanishing condition, so `imaginaryOnDerived_of_inducing` applies.

`exists_compactType_of_imaginarySeries` applies the unitary estimate to every member of a finite irreducible orthogonal decomposition of this series. Each contains a compact type satisfying `MeetsGradingBound`. This is an internal step toward the separate root conditions in the definition of a fine type.
