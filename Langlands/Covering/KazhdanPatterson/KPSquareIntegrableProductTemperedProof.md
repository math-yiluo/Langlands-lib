# Temperedness of normalized products of square-integrable genuine factors

`Langlands.KazhdanPatterson.kpSquareIntegrableProductTempered` proves `KPSquareIntegrableProductTemperedStatement`, the temperedness assertion used in Zou's Proposition 3.17(1). For a nonempty block shape and the specified Kazhdan–Patterson covers, every realization of the product of the irreducible square-integrable factors is tempered modulo the centre for every Haar measure on the central quotient. The proof uses the comparison data supplied by `IsKPInducedProduct`. It does not require irreducibility of the product.

## Bounds on Jacquet modules

For each factor, irreducibility gives admissibility by `kpGenuine_isAdmissible_of_isIrreducible'`. Use the Haar measure `Measure.haar` on its central quotient to obtain a unitary central character and square integrability of its smooth coefficients. The Iwahori index estimate in [KPMaximalRay](KPMaximalRay.md) gives absolute value at most one for every eigenvalue of each normalized maximal Jacquet test.

Unpack the product as normalized induction of a metaplectic tensor product. A minimal Weyl representative pulls each maximal cut back to an initial segment on each source block. [KPInnerRay](KPInnerRay.md) gives the corresponding inner operators. [KPUnitDiscTensor](KPUnitDiscTensor.md) and [KPRelativeDisc](KPRelativeDisc.md) propagate the bounds to the refined Levi using the span of translates of the tensor image. [KPCutRefinementDisc](KPCutRefinementDisc.md) identifies these refinements with the source intersections. Finally [KPGeometricDisc](KPGeometricDisc.md) transfers their bounds through the graded pieces of the geometric filtration to every maximal Jacquet module of the product.

## Admissibility, central character and integration

The inducing Levi representation is irreducible by the tensor product condition, hence admissible. Normalized induction preserves admissibility by `isAdmissible_kpNormalizedInduction`, and the product is isomorphic to that induction. The product has the specified scalar character by `IsKPInducedProduct.hasScalarCharacter`. It is nonzero because the rank is positive, so the character has open kernel. Its modulus is one by `IsGenuineMetaplecticTensorProduct.norm_character_eq_one_of_weighted_sum_eq_zero` applied to the factor characters with all exponents zero.

Apply `tempered_of_maximal_unitDisc` from [KPTemperedSufficiency](KPTemperedSufficiency.md). For any $\delta>0$, finite-dimensional compression gives strict decay relative to the volume weights for exponent $2+\delta$. [KPTemperedCartan](KPTemperedCartan.md) converts this into integrability on the central quotient. Here the Haar measure is the arbitrary one in the conclusion.
