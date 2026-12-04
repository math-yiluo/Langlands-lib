# V.3.1 in the fibers of the actual semistandard Fourier family

This module proves `Langlands.HarishChandraSchwartz.RationalSemistandardFourierFiberTransportStatement`.
The theorem is `Langlands.HarishChandraSchwartz.rationalSemistandardFourierFiberTransport`.
Fix the I.1 normalization of the quotient Haar measures
(`SourceMeasure.IntrinsicQuotientNormalization`), a full index `t`, a
semistandard index `q`, a compact lift `n` of a relative Weyl transporter and an
actual unitary inducing representative `A`. The theorem says that the actual
normalized comparison `C.fiberComparison t q n A` preserves two things. The first
is the normalized coefficient map `E_P^G` of the intrinsic Fourier fibers
(`rationalSemistandardFourierFiberCoefficient`). The second is the
inverse-formal-degree V.2 product form (`rationalSemistandardFourierFiberForm`).
This is Lemma V.3.1 of J.-L. Waldspurger, *La formule de Plancherel pour les
groupes p-adiques (d'après Harish-Chandra)* (2003), read in the fibers used by
VII.1.1(ii) and VII.1.4.

## Route of the Lean proof

By `WeylSectionComparisonData.fiberComparison_isActual`, on each representative
the comparison is heterogeneously equal to `WeylComparison.comparisonAtOne` of a
dynamic comparison family `U` that satisfies
`ActualConjugateLeviCoherence.PreservesCoefficientsAndForms`. Here
`comparisonAtOne` is `targetFiberEquiv ∘ U 1 ∘ sourceFiberEquiv⁻¹`. So the proof
shows that both fiber identifications carry the dynamic coefficient maps and forms
(`ActualConjugateLeviCoherence.coefficientMap` and `formalDegreeForm`) to the
intrinsic ones. It then uses the preservation at the unit parameter.

1. **The compact bridge** (namespace `RationalSemistandard.CoefficientFiber`).
   `CoefficientFiber.fiberEquiv` is the identity left translation followed by the
   inverse positive-Levi normalization comparison (`fiberEquiv_apply`, by `rfl`).
   - `leviIntegrand_leftTranslation_one`: the identity translation preserves each
     compact coefficient integrand. It is computed pointwise with
     `TranslatedCoefficientValue.leviCoefficientLeftTranslation_eval` and
     `conjugateValue_contraction` at the point `1` of the ambient group.
   - `coefficientMap_transport_fiberEquiv`: combining this with
     `CompactInduction.coefficientMap_transport`, the intrinsic compact
     coefficient map of `transport e (fiberEquiv v)` is the dynamic
     `leviCoefficientMap` of `v`, for any inducing equivalence `e`.
   - `leviProductForm_leftTranslation_one` (Fubini form of the product form and
     `conjugateValue_inner`) and `CompactInduction.productForm_equiv` give
     `productForm_transport_fiberEquiv`. The intrinsic compact product form
     agrees with the dynamic `leviProductForm`, for arbitrary inducing positive
     forms, since the inducing representation is irreducible.
   - `formalDegreeProductForm_transport_fiberEquiv` rescales both sides by their
     formal degrees (`formalDegreeProductForm_eq`, `leviFormalDegreeProductForm_eq`).
     The forms then agree whenever the two formal degrees are equal.
2. **The two fiber identifications** (namespace `RationalSemistandard.WeylComparison`).
   - `sourceFiberEquiv_eq` and `targetFiberEquiv_eq` write
     `sourceFiberEquiv` and `targetFiberEquiv` as `fiberEquiv` followed by a
     transport along some inducing equivalence.
   - The lemmas `coefficientMap_sourceFiberEquiv`, `coefficientMap_targetFiberEquiv`,
     `formalDegreeForm_sourceFiberEquiv` and `formalDegreeForm_targetFiberEquiv`
     then follow from step 1. The target lemmas use the compact
     `(d q).compact = (d t.1).compact`. For the target form, equality of the
     target equivalence with its composite presentation gives equality of both
     arguments of the form by congruence.
   - `coefficientMap_comparisonAtOne` and `formalDegreeForm_comparisonAtOne`
     combine them for an arbitrary comparison at the unit parameter.
3. **Formal degrees.** `sourceFiberFormalDegree_eq` and
   `targetFiberFormalDegree_eq` (module
   `RationalSemistandardFourierDegreeTransport`) identify the dynamic formal
   degrees with the intrinsic ones of `A` and of its Weyl conjugate. They use the
   I.1 normalization and the compatibility `CompatibleHaar` of the dynamic Haar
   data.
4. **Assembly** (namespace `HarishChandraSchwartz`).
   - `fiberCoefficient_comparisonAtOne` and `fiberForm_comparisonAtOne` read
     the intrinsic coefficient maps and product forms in the Fourier fibers.
     The target parabolic is the first projection of the transported index.
     The recentered representative retains the pullback of the source inducing
     object. Reducing these projections identifies the Fourier maps and forms
     with those in the unit-parameter identities. For the form this also
     reduces the projections in the inner-product instance.
   - `rationalSemistandardFourierFiberTransport` substitutes the comparison
     at one supplied by `fiberComparison_isActual`. It applies the two
     preservation identities to the family that this specification uses to
     present the certified comparison on the unitary parameter fibers.
