# The residue automorphism acts on the trivialized unramified line by the character: lemmas

Module `Langlands.Correspondence.Laumon.UnramifiedLineResidueScalarProof`, namespace
`Langlands.Henniart.Laumon`. It contains the lemmas from which the module
`Langlands.Correspondence.Laumon.UnramifiedLineResidueScalar` proves
`UnramifiedLineResidueScalarStatement` (module
`Langlands.Correspondence.Laumon.UnramifiedLineGeometricPointStatement`).

## Setting

`k` is a finite field, `K = k((t))`, `χ` an unramified `ℓ`-adic character of `Gal(K^sep/K)`,
`V = unramifiedLine k ℓ χ` its unramified line, a lisse sheaf on `Spec k`, and `M` the condensed
model of `V` (`(adicSheafEquivCondensedMod ℓ (Spec k)).functor.obj V.obj`). For
`σ' ∈ Gal(K^sep/K)`, `σ = completionRestriction k σ'` acts on the strict target trait, its
restriction to the constants `C = endConstants k` is `constantsGalois k σ`, and it induces the
automorphism `τ = strictResidueGalois σ` of the strict residue field `k̄ = strictResidueRing k`.
`a : Spec k̄ ⟶ Spec k` is `Spec` of `strictResidueBaseHom k`, and
`strictResidueGalois_spec_comp_baseHom` says `Spec τ ≫ a = a`.

The statement to be proved says: for a trivialization `T : La^*(V[0]) ≅ 𝟙`, the endomorphism
`pullbackTransportScalar` of the unit, the composition isomorphism of `L(Spec τ)^* La^*`
carried to the unit by `T`, multiplies the degree-zero cohomology of the stalk complex by
`χ(σ')`. Laumon (1987), (2.1.2.1) and (2.5.2).

## The character on the stalk

`fieldMonodromy_unramifiedLine_constantsGalois`: `constantsGalois k σ` acts on the stalk of `V`
at `fieldGeometricPoint k C` by `χ(σ')`. Proof: the isomorphism `unramifiedLineConstantsEquiv`
intertwines this action with the representation of `Gal(K^sep/K)` on the line, which is
multiplication by the character (`unramifiedLineMonodromy`).

## The residue field and the algebraic closure of the constants (section `Residue`)

- `strictResidueClosureHom : k̄ →+* C̄`, `C̄ = AlgebraicClosure C`: the inverse of the isomorphism
  `strictConstantsResidueEquiv : C ≃+* k̄`, followed by `C → C̄`.
- `strictResidueClosureHom_comp_baseHom`: `k → k̄ → C̄` is the algebra map `k → C̄`.
- `strictResidueClosureHom_strictConstantsResidueEquiv`,
  `strictResidueClosureHom_strictResidueGalois_strictConstantsResidueEquiv` and
  `strictResidueClosureHom_strictResidueGalois`: `strictResidueClosureHom` intertwines `τ` with
  the lift `fieldGaloisLift` to `C̄` of `constantsGalois k σ`. On reductions of constants this is
  `strictConstantsResidue_constantsGalois` and `fieldGaloisLift_algebraMap`; every element of
  `k̄` is such a reduction.
- `spec_map_comp_spec_map_eq`: `t ≫ f = f ≫ g` in commutative rings gives
  `Spec g ≫ Spec f = Spec f ≫ Spec t`.
- `strictResidueClosurePoint : Spec C̄ ⟶ Spec k̄`, `Spec` of `strictResidueClosureHom`;
  `strictResidueClosurePoint_comp_baseHom`: it lies over `fieldGeometricPoint k C`;
  `fieldGaloisSpecIso_hom_comp_strictResidueClosurePoint`: it intertwines
  `fieldGaloisSpecIso (constantsGalois k σ)` with `Spec τ`.

## The residue automorphism on sections (section `ResidueSection`)

- `surjective_scalarEndRingHom_strictResidueRing`: every endomorphism of the unit on `Spec k̄` is
  a constant scalar, by `bijective_scalarEndRingHom` (module
  `Langlands.AlgebraicGeometry.ProEtaleSectionPullbackScalar`), `k̄` being separably closed
  (`isSepClosed_strictResidueRing`).
- `upperStarSectionMap_strictResidueGalois`: for every isomorphism `w : 𝟙 ⟶ a^* M`,
  `upperStarSectionMap _ (Spec τ) _ M w = scalarEndRingHom ℓ (Spec k̄) (χ(σ')) ≫ w`.
  Proof: pull `w` back along `strictResidueClosurePoint` to a section on `Spec C̄` over
  `fieldGeometricPoint k C`. By `upperStarSectionMap_fieldGaloisSpecIso_eq` (module
  `Langlands.Correspondence.Laumon.FieldMonodromySectionScalar`) and the stalk lemma above,
  pulling that section back along `fieldGaloisSpecIso (constantsGalois k σ)` multiplies it by
  `χ(σ')`. The descent lemma `εIso_hom_comp_map_comp_εIso_inv_eq` (with `m = Spec τ`,
  `p = strictResidueClosurePoint`, `g = fieldGaloisSpecIso _`) shows that the endomorphism
  `(Spec τ)^* w ≫ w⁻¹` of the unit on `Spec k̄` pulls back to the scalar `χ(σ')` on `Spec C̄`, and
  `eq_scalarEndRingHom_of_εIso_conj` (scalars are onto on `Spec k̄` and injective on `Spec C̄`)
  shows that it is the scalar `χ(σ')`. Composing with `w` gives the claim.

## Degree-zero complexes (section `Derived`)

For a general coefficient ring `Λ`, `p : S ⟶ T` and a module object `M` on `T`, the morphism
`leftDerivedSingleHom (p)^*⟦Λ⟧ (𝟙 _) : L((p)^*⟦Λ⟧)(M[0]) ⟶ ((p)^*⟦Λ⟧ M)[0]` is an isomorphism
(module `Langlands.CategoryTheory.LeftDerivedSingleHom`).

- `exists_isIso_singleFunctor_map_eq`: for `e : L((p)^*⟦Λ⟧)(M[0]) ≅ 𝟙`, there is an isomorphism
  `w : 𝟙 ⟶ (p)^*⟦Λ⟧ M` with `e⁻¹ ≫ leftDerivedSingleHom (p)^*⟦Λ⟧ (𝟙 _) = w[0]`. Proof: the
  composite `e⁻¹ ≫ leftDerivedSingleHom` is an isomorphism `𝟙[0] ≅ ((p)^*⟦Λ⟧ M)[0]`, and the
  functor `M ↦ M[0]` is fully faithful; `w` is the preimage.
- `pullbackTransportScalar_eq_singleFunctor_map`: let `h : m ≫ a = a`, let
  `T : L((a)^*⟦Λ⟧)(M[0]) ≅ 𝟙` with `T⁻¹ ≫ leftDerivedSingleHom = w[0]`, and suppose
  `upperStarSectionMap Λ m h M w = s ≫ w` for an endomorphism `s` of the unit. Then
  `pullbackTransportScalar Λ h T = s[0]`. Proof: compose both sides with the isomorphism
  `T⁻¹ ≫ leftDerivedSingleHom`. On the left, the definition of `pullbackTransportScalar` and
  `leftDerivedUpperStarCompOfEq_inv_app_single` (module
  `Langlands.AlgebraicGeometry.ProEtaleDerivedSectionPullback`) give
  `(upperStarSectionMap Λ m h M w)[0]`; on the right, `s[0] ≫ w[0] = (s ≫ w)[0]`. The cancellation
  lemma `eq_of_comp_eq_comp_of_comp_eq_id` removes the isomorphism.

## Stalk cohomology on a point (section `Point`)

Let `F` be a commutative ring and `Spec F` the point.

- `homologyFunctor_zero_map_singleFunctor_regularEndRingHom`: for a constant `a ∈ Γ Λ`, the
  multiplication by `a` on the regular module, placed in degree zero, induces the multiplication
  by `a` on the degree-zero cohomology of the stalk complex `RΓ(Spec ℤ, Rπ_*(Λ[0]))`. Proof:
  `pointSectionsHomEquiv` (module `Langlands.Correspondence.Laumon.PointStalkHom`) identifies
  this cohomology with `Hom(Lπ^* Λ, Λ[0])`, compatibly with maps (`pointSectionsHomEquiv_map`)
  and with the scalars (`pointSectionsHomEquiv_smul`), which act by precomposition with
  `pointUnitScalar`. By `pointUnitShiftIso_inv_comp_map` (module
  `Langlands.Correspondence.Laumon.PointUnitEnd`), `pointUnitScalar 0 a` is the conjugate of the
  multiplication by `a` under `Lπ^* Λ ≅ Λ[0]`. The multiplications by constants are central among
  the endomorphisms of the regular module (`comp_regularEndRingHom_eq`), hence also among those
  of `Λ[0]`, and `comp_eq_comp_of_iso_conj` concludes.
- `homologyFunctor_zero_map_pointComplexMap_eq_smul`: the same for an endomorphism `P` of the unit
  with `P = s[0]` and `s` the multiplication by `a`.
- `homologyFunctor_zero_map_pointComplexMap_pullbackTransportScalar`: let `p : Spec F ⟶ B`,
  `h : m ≫ p = p`, `V = M[0]`, `T : Lp^* V ≅ 𝟙`, and suppose that pulling back along `m`
  multiplies every isomorphism `w : 𝟙 ⟶ p^* M` by the multiplication `s` by `a ∈ Γ Λ`. Then
  `pullbackTransportScalar Λ h T` induces the multiplication by `a` on the degree-zero cohomology
  of the stalk complex. Proof: `exists_isIso_singleFunctor_map_eq`,
  `pullbackTransportScalar_eq_singleFunctor_map` and
  `homologyFunctor_zero_map_pointComplexMap_eq_smul`.

  The statement has the form of `UnramifiedLineResidueScalarStatement`: `V` is a variable with
  `V = M[0]`, so that it can be `unramifiedLineComplex`, and `a` is typed with the monoidal
  structure `GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall` on condensed abelian
  groups, the one in the type of `Profinite.PadicAlgCl.constRingHom`. That structure is defined
  as `Sheaf.monoidalCategory`, which the other statements of the file use, so both typings of
  `Γ Λ` are definitionally equal.

## Constants (section `Scalar`)

`scalarEndRingHom_asHom_eq_regularEndRingHom`: on a scheme `Y`, `scalarEndRingHom ℓ Y c` is the
multiplication by the constant global section `c` of the regular module
(`Mod.regularEndRingHom (condensedRingScalarSections _ Y (constRingHom ℓ c))`). Proof:
`scalarEndRingHom_eq_map` (weil-conjectures) writes it as the image of `c` under the functor
`upperStarFromPoint Y` on module objects, and `Functor.mapMod_map_regularEndRingHom` computes
this image for the additive lax braided functor `upperStarFromPoint Y`, a left adjoint.

## Instances

The file removes the instance `ModuleRingedComparison.internalPullMonoidal`, as the module
`Langlands.AlgebraicGeometry.ProEtaleSectionPullbackScalar` does, and uses the derived categories
given by `HasDerivedCategory.ofIsGrothendieckAbelian`, as the statement module does.
