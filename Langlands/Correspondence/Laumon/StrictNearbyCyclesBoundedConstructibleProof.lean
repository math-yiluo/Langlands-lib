import Langlands.Correspondence.Laumon.IsolatedNearbyCyclesSummandReductionStatement
import Langlands.Correspondence.Laumon.StrictChartNearbyConstructibleProof
import WeilConjectures.SixFunctors.NearbyCycles.TraitChange
import WeilConjectures.TraceFormula.Specialization.NearbyFiniteness

/-!
# Bounded constructibility of strict-chart nearby cycles with rational ℓ-adic coefficients

Deligne's finiteness theorem over the completed trait descends to each affine open of the
strict chart by invariance under change of strictly henselian trait. The comparison of
geometric generic fibres identifies the resulting nearby cycles with those of `traitNearbyModel`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

/-- Transfer geometric nearby-cycle finiteness along an injective unramified local map of
strictly henselian traits into `κ⟦t⟧`, with the same special fibre. -/
private theorem boundedConstructible_geometricNearbyCycles_of_completion
    {ℓ : ℕ} [Fact ℓ.Prime]
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [IsStrictlyHenselianLocalRing R] {κ : Type u} [Field κ] [IsSepClosed κ]
    [Fact (ringChar κ).Prime] [Fact (ringChar κ ≠ ℓ)]
    {ι : R →+* PowerSeries κ} [IsLocalHom ι]
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {a : R →+* Ω} {c : Ω →+* traitGenericField κ}
    {Y Y' : Scheme.{u}}
    (hι : Function.Injective ι) (hun : maximalIdeal (PowerSeries κ) = (maximalIdeal R).map ι)
    (ha : Function.Injective a) (halg : letI := a.toAlgebra; Algebra.IsAlgebraic R Ω)
    (hc : c.comp a = (algebraMap (PowerSeries κ) (traitGenericField κ)).comp ι)
    (N : NearbyCyclesModel Y Y') (q : N.total ⟶ Spec (.of R)) [LocallyOfFiniteType q]
    [QuasiCompact q] [IsSeparated q] (g : N.generic ⟶ Spec (.of Ω))
    (hj : IsPullback N.j g q (Spec.map (CommRingCat.ofHom a))) (s : Y' ⟶ Spec (.of κ))
    (hi : IsPullback N.i s q
      (Spec.map (CommRingCat.ofHom ((PowerSeries.constantCoeff (R := κ)).comp ι))))
    {B : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology N.total) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) N.total))}
    (hB : boundedConstructible _ B) :
    boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ) Y')
      ((N.geometric.nearbyCycles (Profinite.padicAlgClRingObj ℓ)).obj B) := by
  obtain ⟨Z, t, q', ht⟩ : ∃ (Z : Scheme.{u}) (t : Z ⟶ N.total) (q' : Z ⟶ trait κ),
      IsPullback t q' q (Spec.map (CommRingCat.ofHom ι)) :=
    ⟨_, _, _, IsPullback.of_hasPullback _ _⟩
  have : LocallyOfFiniteType q' :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) ht ‹_›
  have : QuasiCompact q' := MorphismProperty.of_isPullback (P := @QuasiCompact) ht ‹_›
  have : IsSeparated q' := MorphismProperty.of_isPullback (P := @IsSeparated) ht ‹_›
  obtain ⟨G, j', g', hj'⟩ : ∃ (G : Scheme.{u}) (j' : G ⟶ Z)
      (g' : G ⟶ Spec (.of (traitGenericField κ))), IsPullback j' g' q' (traitGenericPoint κ) :=
    ⟨_, _, _, IsPullback.of_hasPullback _ _⟩
  have hspecial : N.i ≫ q = (s ≫ traitClosedPoint κ) ≫ Spec.map (CommRingCat.ofHom ι) := by
    rw [hi.w, Category.assoc, traitClosedPoint, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  obtain ⟨i', hit, hiq⟩ : ∃ i' : Y' ⟶ Z, i' ≫ t = N.i ∧ i' ≫ q' = s ≫ traitClosedPoint κ :=
    ⟨ht.lift _ _ hspecial, ht.lift_fst _ _ _, ht.lift_snd _ _ _⟩
  have hi' : IsPullback i' s q' (traitClosedPoint κ) := by
    refine IsPullback.of_right ?_ hiq ht
    rw [hit, traitClosedPoint, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    exact hi
  have hgeneric : (j' ≫ t) ≫ q = (g' ≫ Spec.map (CommRingCat.ofHom c)) ≫
      Spec.map (CommRingCat.ofHom a) := by
    rw [Category.assoc, ht.w, ← Category.assoc, hj'.w, Category.assoc, Category.assoc,
      traitGenericPoint, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, hc]
  obtain ⟨γ, hγj, hγg⟩ : ∃ γ : G ⟶ N.generic, γ ≫ N.j = j' ≫ t ∧
      γ ≫ g = g' ≫ Spec.map (CommRingCat.ofHom c) :=
    ⟨hj.lift _ _ hgeneric, hj.lift_fst _ _ _, hj.lift_snd _ _ _⟩
  let M : NearbyCyclesModel Z (Over.mk s).left := ⟨Z, G, j', i', j'⟩
  let φ : M.Hom N.geometric t (𝟙 Y') :=
    { total := t
      generic := γ
      comm_j := hγj
      comm_i := (Category.id_comp _).trans hit.symm
      comm_ε := hγj }
  have hM : M.IsTraitModel := ⟨⟨q', g', inferInstance, inferInstance, inferInstance, hj', hi'⟩⟩
  have hker : RingHom.ker ((PowerSeries.constantCoeff (R := κ)).comp ι) = maximalIdeal R := by
    rw [← RingHom.comap_ker, ker_constantCoeff_eq_maximalIdeal, maximalIdeal_comap]
  have hBj := boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ N.j B hB
  have : @LocallyOfFiniteType N.geometric.total _ q := ‹LocallyOfFiniteType q›
  have : @QuasiCompact N.geometric.total _ q := ‹QuasiCompact q›
  have : @IsSeparated N.geometric.total _ q := ‹IsSeparated q›
  have hExchange := NearbyCyclesModel.Hom.isIso_pullbackExchange_app_of_isPullback_trait
    (ℓ := ℓ) (a₂ := algebraMap (PowerSeries κ) (traitGenericField κ))
    (b₂ := PowerSeries.constantCoeff (R := κ))
    hι hun ha (algebraMap_traitGenericField_injective κ) halg
    (isAlgebraic_traitGenericField κ) hc hker (ker_constantCoeff_eq_maximalIdeal κ)
    φ q g hj s hi q' g' hj' s hi' ht hγg hBj
  have hNearby := NearbyCyclesModel.boundedConstructible_geometricNearbyCycles_obj
    M hM (boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ t B hB)
  exact (boundedConstructible _).prop_of_iso
    ((asIso ((φ.pullbackExchange (Profinite.padicAlgClRingObj ℓ)).app B)).symm ≪≫
      (leftDerivedUpperStarId (Profinite.padicAlgClRingObj ℓ) Y').app _) hNearby

/-- The geometric nearby cycles of the strict chart with an algebraically closed generic
field preserve bounded constructibility. -/
private theorem boundedConstructible_algebraicTraitNearbyCycles_padicAlgCl
    {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Finite k] (hℓ : ringChar k ≠ ℓ)
    {A : Type u} [CommRing A] (ι : A →+* endStrictRing k) {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A))
    [LocallyOfFiniteType (strictChartStructure ι f)] [QuasiCompact (strictChartStructure ι f)]
    {K : DerivedCategory (Mod (Sheaf (Scheme.ProEt.topology (strictChart ι f)) Ab.{u + 1})
      (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (strictChart ι f)))}
    (hK : boundedConstructible _ K) :
    boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (strictChartSpecial ι f))
      (((algebraicTraitNearbyModel ι f).nearbyCycles (Profinite.padicAlgClRingObj ℓ)).obj K) := by
  have := isAlgClosed_endConstants k
  have : CharP (endConstants k) (ringChar k) :=
    charP_of_injective_ringHom (endConstantsHom k).injective (ringChar k)
  have : Fact (ringChar (endConstants k)).Prime :=
    ⟨ringChar.eq (endConstants k) (ringChar k) ▸ CharP.char_is_prime k (ringChar k)⟩
  have : Fact (ringChar (endConstants k) ≠ ℓ) :=
    ⟨ringChar.eq (endConstants k) (ringChar k) ▸ hℓ⟩
  have : IsAlgClosed (algebraicGenericClosure k) :=
    AlgebraicClosure.isAlgClosed (endGenericClosure k)
  have : CompactSpace (strictChart ι f) :=
    QuasiCompact.compactSpace_of_compactSpace (strictChartStructure ι f)
  have : LocallyOfFiniteType
      (pullback.snd (strictChartStructure ι f) (strictTraitSpecialPoint k)) :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType) (IsPullback.of_hasPullback _ _) ‹_›
  have : QuasiCompact (pullback.snd (strictChartStructure ι f) (strictTraitSpecialPoint k)) :=
    MorphismProperty.of_isPullback (P := @QuasiCompact) (IsPullback.of_hasPullback _ _) ‹_›
  have : IsNoetherian (strictChartSpecial ι f) := isNoetherian_of_locallyOfFiniteType
    (pullback.snd (strictChartStructure ι f) (strictTraitSpecialPoint k))
  obtain ⟨n, V, hV⟩ := exists_affineOpens_cover_of_compactSpace (strictChart ι f)
  let M : NearbyCyclesModel (strictChart ι f) (Over.mk (strictChartSpecialConstants ι f)).left :=
    algebraicTraitNearbyModel ι f
  refine boundedConstructible_of_openCover _
    (fun a ↦ (M.i ⁻¹ᵁ (V a).1 : (strictChartSpecial ι f).Opens))
    (fun x ↦ hV (M.i.base x)) _ fun a ↦ ?_
  let U := (V a).1
  have : IsAffine U := (V a).2
  have : IsAffineHom (U.ι ≫ strictChartStructure ι f) := inferInstance
  have : @LocallyOfFiniteType (M.restrict U).total _ (U.ι ≫ strictChartStructure ι f) :=
    (inferInstance : LocallyOfFiniteType (U.ι ≫ strictChartStructure ι f))
  have : @QuasiCompact (M.restrict U).total _ (U.ι ≫ strictChartStructure ι f) := by
    change QuasiCompact (U.ι ≫ strictChartStructure ι f)
    exact quasiCompact_iff_forall_isAffineOpen.mpr
      fun _ hW ↦ (hW.preimage (U.ι ≫ strictChartStructure ι f)).isCompact
  have : @IsSeparated (M.restrict U).total _ (U.ι ≫ strictChartStructure ι f) :=
    IsSeparated.of_isAffineHom (U.ι ≫ strictChartStructure ι f)
  have := M.isIso_pullbackExchange_restrictHom (Profinite.padicAlgClRingObj ℓ) U
  refine (boundedConstructible _).prop_of_iso
    ((asIso ((M.restrictHom U).pullbackExchange (Profinite.padicAlgClRingObj ℓ))).app K).symm ?_
  exact boundedConstructible_geometricNearbyCycles_of_completion
    (ι := strictTraitCompletion k)
    (a := (algebraMap (endUnramifiedField k) (algebraicGenericClosure k)).comp
      (endStrictRing k).subtype)
    (c := algebraicCompletionHom k)
    (strictTraitCompletion_injective k) (maximalIdeal_powerSeries_eq_map_strictTraitCompletion k)
    (injective_strictRing_algebraicGenericClosure k)
    (isAlgebraic_strictRing_algebraicGenericClosure k)
    (algebraicCompletionHom_comp_strict k) (M.restrict U)
    (U.ι ≫ strictChartStructure ι f)
    ((M.j ⁻¹ᵁ U).ι ≫
      pullback.snd (strictChartGenericPoint ι f) (Spec.map (CommRingCat.ofHom
        (algebraMap (endUnramifiedField k) (algebraicGenericClosure k)))))
    ((isPullback_morphismRestrict M.j U).paste_vert (isPullback_algebraicTraitNearbyModel_j f))
    ((M.i ⁻¹ᵁ U).ι ≫ strictChartSpecialConstants ι f)
    ((isPullback_morphismRestrict M.i U).paste_vert (isPullback_strictChartSpecialConstants f))
    (boundedConstructible_leftDerivedUpperStar_obj_of_scheme _ U.ι K hK)

/-- Nearby cycles on finite-type strict charts preserve bounded constructible complexes of
`ℚ̄_ℓ`-modules when `ℓ` is different from the residue characteristic. -/
theorem strictNearbyCyclesBoundedConstructible :
    StrictNearbyCyclesBoundedConstructibleStatement.{u} := by
  intro ℓ _ k _ _ hℓ A _ ι X f _ _ K hK
  have := isIso_nearbyGenericFibreComparison ι f (Profinite.padicAlgClRingObj ℓ) K
  exact (boundedConstructible _).prop_of_iso
    (asIso (nearbyGenericFibreComparison (Profinite.padicAlgClRingObj ℓ) ι f K)).symm
    (boundedConstructible_algebraicTraitNearbyCycles_padicAlgCl hℓ ι f hK)

end Langlands.Henniart.Laumon
