# Conjugate transport of convergence domains and the contragredient scalar

Lean module: `Langlands.Representation.Plancherel.DynamicOppositeContragredientDomain`.

The Library proves in `DynamicOppositeContragredientScalarProof` that the canonical scalar of
the smooth contragredient `A^∨` is the canonical scalar of `A` composed with inversion of the
unramified parameter, `j(A^∨ ⊗ z⁻¹) = j(A ⊗ z)` (Waldspurger (2003), IV.3 (2)), provided the
convergence sets of `A` are carried by inversion into the full convergence regions of `A^∨`
(`conditionalDynamicOppositeContragredientScalar`). This module proves those inclusions when
`A` is admissible with an invariant positive definite Hermitian form, and states the resulting
identity with no further convergence hypothesis. The route is through the complex conjugate:
`Ā ≅ A^∨`, conjugation carries convergence of the intertwining integrals at a parameter to
convergence at the conjugate parameter, and for unitary `A` the Library already exchanges the
forward and reverse regions under conjugate inversion.

## Weak integrals along a conjugate equivalence

Namespace `Langlands.HarmonicAnalysis.SmoothWeakIntegral`. `E : ρ̄ ≅ σ` is an equivalence
between the complex conjugate `ConjSpace.rep ρ` and `σ`.

- `conjEquivDual E ℓ` is the smooth functional `v ↦ conj ℓ(E v)` of `ρ` defined by a smooth
  functional `ℓ` of `σ` (`conjEquivDual_apply`).
- `HasIntegral.conjEquiv`: if `v` is the weak integral of `f` for `ρ`, then `E v̄` is the weak
  integral of `x ↦ E (f x)‾` for `σ`. Each functional of `σ` is the conjugate of the functional
  `conjEquivDual E ℓ` of `ρ`, and the integral commutes with complex conjugation
  (`integral_conj`).

## Conjugate transport of the full domain

Namespace `Langlands.Plancherel.StandardIntertwining`, for a semidirect decomposition
`P = M ⋉ U` of a locally compact nonarchimedean group and an opposite subgroup `U'`.

- `conjTwistEquiv`: `Ā ≅ B` gives `conj(A ⊗ χ₁) ≅ B ⊗ χ₂` when `χ₂ = χ̄₁` pointwise.
- `conjLeviInflatedEquiv`: `Ā ≅ B` gives an equivalence of the conjugate of the inflated
  inducing representation of `A` (the representation of `P` twisted by the real half modulus)
  with that of `B`; the half modulus is real, so its conjugate is itself.
- `conjLeviInductionEquiv`: the conjugate of the normalized induction of `A` is equivalent to
  the normalized induction of `B`, by `Induction.conjSmoothInducedEquiv` followed by
  `Induction.smoothInducedEquiv`; `conjLeviInductionEquiv_eval` evaluates it pointwise.
- `domain_eq_top_of_conjEquiv`: if the standard intertwining integral of `A` converges on every
  induced vector (`domain h hU U' A ν = ⊤`), so does that of `B`. Every induced vector of `B`
  is the image of the conjugate of an induced vector `f` of `A`; its integrand is the image
  under `E` of the conjugate of the integrand of `f`, and `HasIntegral.conjEquiv` transports the
  weak integral.
- `domain_twist_eq_top_of_conjEquiv`: the same for the twists `A ⊗ χ₁` and `B ⊗ χ̄₁`.

## The dynamic opposite domains

Namespace `Langlands.Plancherel.DynamicOppositeContragredientDomain`. Here `χ : 𝔾ₘ ⟶ G` is a
cocharacter, `K` a compact open subgroup and `A` a smooth representation of the dynamic Levi
`levi χ`; `hPK` and `hOppK` are the Iwasawa factorizations `G = P K` and `G = P̄ K`.

- `forwardFullDomainRegion_of_conjEquiv`, `reverseFullDomainRegion_of_conjEquiv`: when
  `Ā ≅ B` and the transported characters of `w` and `z` are complex conjugate, `z` in the
  forward (reverse) full region of `A` gives `w` in that of `B`.
- `mem_forwardFullDomainRegion_of_reverse`: for admissible `A` with an invariant positive
  definite form, the conjugate inverse `unramifiedConjInv z` of a parameter `z` in the reverse
  full region lies in the forward full region. This is the reverse-to-forward counterpart of the
  Library's `mem_reverseFullDomainRegion_of_forward` and is proved the same way, by
  `domain_eq_top_of_forward` (`OppositeIntertwiningConjugateDomain`) with the roles of the
  parabolic and its opposite exchanged. The Haar measure of `levi χ` used there is right
  invariant because `levi χ` is unimodular (`levi_modularCharacter_eq_one`), and the reciprocity
  of the Haar measures of the two radicals is
  `dynamicOppositeHaarReciprocity_of_reflection_centralSplitTorus`.
- `parameterTransport_inv_eq_conj_conjInv`: on `levi χ` the character of `z⁻¹` is the complex
  conjugate of the character of `unramifiedConjInv z`.
- `inv_mem_reverseFullDomainRegion_contragredient`,
  `inv_mem_forwardFullDomainRegion_contragredient`: for admissible `A` with an invariant
  positive definite form, inversion carries the forward (reverse) full region of `A` into the
  reverse (forward) full region of `A^∨`. A parameter `z` of the forward region gives
  `unramifiedConjInv z` in the reverse region of `A`; conjugate transport along
  `conjEquivSmoothContragredient : Ā ≅ A^∨` (`DiscreteSeriesOrbitSymmetry`) then gives `z⁻¹` in
  the reverse region of `A^∨`, by the previous lemma.
- `conditionalCanonicalRationalScalar_contragredient`: for such `A`, and when `K` is stable under
  the Levi projections of the dynamic parabolic and of its opposite (`hKsplit`, `hOppKsplit`),
  the canonical scalar of `A^∨` is `rationalUnramifiedFunctionFieldInversion` of the canonical
  scalar of `A`, for any continuation data, convergence sets and irreducibility loci on the two
  sides. It is `conditionalDynamicOppositeContragredientScalar` with the two inclusions above.

## Source

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333, IV.3 (2), used in Remarque VIII.2.2
for the contragredient invariance of the Plancherel density.
