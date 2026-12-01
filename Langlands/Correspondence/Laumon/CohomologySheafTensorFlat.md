# Cohomology sheaves of a tensor product with a flat module

Module `Langlands.Correspondence.Laumon.CohomologySheafTensorFlat`.

## Setting

`E = adicSheafEquivCondensedMod ℓ X` is the equivalence between `ℓ`-adic sheaves on a scheme `X`
and module objects over the condensed ring `ℚ̄_ℓ` on the pro-étale site of `X`. The `i`-th
cohomology sheaf of a bounded constructible complex `K` is
`𝓗ⁱ(K) = curveCohomologySheaf ℓ X K i = E⁻¹(Hⁱ(K))` (module `EulerPoincare`). The tensor product
of bounded constructible complexes on `X` is the derived tensor product; it is available for
`X` an object of `Over (Spec k)` with `X → Spec k` locally of finite type and quasi-compact, `k` a
field with `char k ≠ ℓ`. These are the hypotheses of the second part below.

## Results

For a flat module `B₀` over `ℚ̄_ℓ` on `X` and an object `B` of `Dᵇc(X)` with
`B ≅ B₀[0]` (the image of `B₀` under `DerivedCategory.singleFunctor _ 0`):

* `homologyTensorSingleIso`: `Hⁱ(K ⊗ B₀[0]) ≅ Hⁱ(K) ⊗ B₀` for every complex `K` in the derived
  category of modules over the condensed ring `condensedRingObj Λ X`, on any scheme `X`, for any
  commutative condensed ring `Λ` and flat module `B₀`.
* `curveCohomologySheafTensorIso`: `𝓗ⁱ(K ⊗ B) ≅ E⁻¹(Hⁱ(K) ⊗ B₀)`.
* `nonempty_curveCohomologySheaf_tensor_iso`: there is an isomorphism
  `𝓗ⁱ(K ⊗ B) ≅ 𝓗ⁱ(K) ⊗ E⁻¹(B₀)`, the tensor product on the right being that of `ℓ`-adic sheaves.
* `upperStarInverseTensorIsoOfUnit`: for a morphism `t : T ⟶ X` (any schemes) and module objects
  `M`, `B₀`, an isomorphism `t^*B₀ ≅ 𝟙` of module objects gives
  `t^*E⁻¹(M ⊗ B₀) ≅ t^*E⁻¹(M)`.
* `geometricStalkDimension_eq_of_upperStar_iso`: `ℓ`-adic sheaves `H`, `H'` with
  `t^*H ≅ t^*H'` for `t : Spec Ω ⟶ X` have the same stalk dimension `geometricStalkDimension` at
  `t`.
* `geometricStalkDimension_curveCohomologySheaf_tensor`: if moreover `t^*B₀ ≅ 𝟙` for a point
  `t : Spec Ω ⟶ X` with values in a field `Ω`, then `𝓗ⁱ(K ⊗ B)` and `𝓗ⁱ(K)` have the same
  geometric stalk dimension at `t`.

For the Tate twists `ℚ̄_ℓ,X(d) = tateTwist X ℓ d` (weil-conjectures, module
`WeilConjectures.TateTwist.ProEtale`), on `X` over a field `k` in which `ℓ` is invertible:

* `neZero_natCast_of_specHom`: if `n ≠ 0` in a field `k` and there is a morphism
  `Spec Ω ⟶ Spec k`, then `n ≠ 0` in `Ω`.
* `upperStarTateTwistIsoUnitOfIsSepClosed`: `t^*ℚ̄_ℓ,X(d) ≅ 𝟙` for every point `t : Spec Ω ⟶ X`
  with values in a separably closed field `Ω` and every `d ∈ ℤ`.
* `geometricStalkDimension_curveCohomologySheaf_tensor_tateTwist`: for `X` separated, locally of
  finite type and quasi-compact over `k` with `char k` a prime `≠ ℓ`, `𝓗ⁱ(K ⊗ ℚ̄_ℓ(d))` and
  `𝓗ⁱ(K)` have the same geometric stalk dimension at every point with values in a separably
  closed field. Here `ℚ̄_ℓ(d)` is `boundedConstructibleTateTwist ℓ X d 0`.
* `genericStalk_finrank_eq` in `LisseStalkDimension` identifies the generic dimension with the geometric stalk dimension at the generic geometric point.
* `genericRank_tensor_tateTwist`: `r(K ⊗ ℚ̄_ℓ(d)) = r(K)` for `X` integral.
* `stalkDimension_tensor_tateTwist`, `stalkRank_tensor_tateTwist`: over a finite field `k`,
  `dim 𝓗ⁱ(K ⊗ ℚ̄_ℓ(d))_z̄ = dim 𝓗ⁱ(K)_z̄` and `r_z(K ⊗ ℚ̄_ℓ(d)) = r_z(K)` at every closed point
  `z`.

These are the facts that a Tate twist, being lisse of rank one, changes no ranks, used in
G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture de
Weil*, Publ. Math. IHÉS 65 (1987), proof of Proposition (2.3.1.1), pp. 158–159.

## Proofs

* `homologyTensorSingleIso`: `derivedTensorRightSingleIso` (module `WeilTensorDegreeZero`)
  identifies `- ⊗ B₀[0]` with the functor induced on derived categories by the exact functor
  `- ⊗ B₀`. That functor commutes with homology (`Functor.mapDerivedCategoryHomologyFunctorIso`).
* `curveCohomologySheafTensorIso`: the tensor product of `Dᵇc(X)` is that of the ambient derived
  category, so `(K ⊗ B).obj = K.obj ⊗ B.obj`. Then apply `B ≅ B₀[0]`,
  `homologyTensorSingleIso` and `E⁻¹`.
* `nonempty_curveCohomologySheaf_tensor_iso`: `E` admits a monoidal structure
  (`nonempty_monoidal_adicSheafEquivCondensedMod_functor`, weil-conjectures), hence so does its
  inverse (`Equivalence.inverseMonoidal`), whose tensor comparison gives
  `E⁻¹(M ⊗ B₀) ≅ E⁻¹M ⊗ E⁻¹B₀`.
* `upperStarInverseTensorIsoOfUnit`: `t^* ∘ E⁻¹ ≅ E⁻¹ ∘ t^*` (`upperStarCondensedModInverseIso`).
  The pullback of module objects is strong monoidal, so `t^*(M ⊗ B₀) ≅ t^*M ⊗ t^*B₀`. Then
  `t^*B₀ ≅ 𝟙` and the right unitor give `t^*M`.
* `geometricStalkDimension_curveCohomologySheaf_tensor`: pull back the isomorphism of
  `curveCohomologySheafTensorIso` along `t`, compose with `upperStarInverseTensorIsoOfUnit`, and
  apply `geometricStalkDimension_eq_of_upperStar_iso`.
* `upperStarTateTwistIsoUnitOfIsSepClosed`: with `f : X ⟶ Spec k` the structure morphism,
  `upperStarTateTwistIso` (weil-conjectures, `WeilConjectures.TateTwist.Pullback`) gives
  `t^*ℚ̄_ℓ,X(d) ≅ ℚ̄_ℓ,Spec Ω(d) ≅ (𝟙)^*ℚ̄_ℓ,Spec Ω(d)`. The last module is trivial by
  `upperStarTateTwistIsoUnitOfSepClosed` (module `GeometricTateTwistTrivial`) for the identity of
  `Spec Ω`, with `ℓ` invertible in `Ω` by `neZero_natCast_of_specHom`.
* `geometricStalkDimension_curveCohomologySheaf_tensor_tateTwist`: apply
  `geometricStalkDimension_curveCohomologySheaf_tensor` with `B₀ = ℚ̄_ℓ,X(d)`. It is flat because
  it is locally free (`isLocallyFree_tateTwist`, `IsLocallyFree.flat`). Also
  `B = ℚ̄_ℓ,X(d)[0]` up to the zero shift (`shiftFunctorZero`), and `t^*B₀ ≅ 𝟙` by
  `upperStarTateTwistIsoUnitOfIsSepClosed`.
* `genericRank_tensor_tateTwist`: termwise in the finite sum defining `genericRank`, by the
  previous item at the generic geometric point (`AlgebraicClosure` of the function field is
  separably closed).
* `stalkDimension_tensor_tateTwist`: `stalkDimension_eq_geometricStalkDimension` (module
  `StalkDimensionBaseChange`) computes both sides at the geometric point
  `X.hom.geometricFiberPointOfFinitePoint z` followed by the projection of the geometric fibre,
  a point with values in an algebraic closure of `k`. Then apply the Tate-twist result.
  `stalkRank_tensor_tateTwist` follows termwise.
