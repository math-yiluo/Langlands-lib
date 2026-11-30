import Langlands.Geometry.Analytic.FixedFieldSiteNormalization
import Langlands.Geometry.Analytic.CompactProbeQuasiEtaleCompactRefinementsProof
import Langlands.Geometry.Analytic.EtaleSiteTranslation

/-! # Coverings under saturation and isometric change of ground field -/

noncomputable section

open CategoryTheory
open Langlands.Analytic.CompatibleAtlasPresentation (localizedSaturationFunctor)
open Langlands.Analytic.SaturatedAtlasPresentation
  (GroundFieldExtensionEtaleStatement etale quasiEtale etaleTopology
    etalePrecoverage EtaleSite compactProbeQuasiEtaleTopology localizedSpaceFunctor
    compactProbeQuasiEtaleCompactRefinements)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w

namespace Langlands.Analytic.SpaceOverField

section CompactProbes

variable {C D : Type*} [Category* C] [Category* D]

private def IsCompactProbe (T : C ⥤ TopCat.{w}) (U : C) : Prop :=
  CompactSpace (T.obj U) ∧ T2Space (T.obj U)

private theorem compactHausdorff_of_iso {U V : TopCat.{w}} (e : U ≅ V)
    (h : CompactSpace U ∧ T2Space U) : CompactSpace V ∧ T2Space V := by
  let _ := h.1
  let _ := h.2
  let a := TopCat.homeoOfIso e
  exact ⟨a.compactSpace, a.t2Space⟩

private theorem IsCompactProbe.of_iso (T : C ⥤ TopCat.{w}) {U V : C} (e : U ≅ V)
    (h : IsCompactProbe T U) : IsCompactProbe T V :=
  compactHausdorff_of_iso (T.mapIso e) h

private def HasFiniteCompactCover (T : C ⥤ TopCat.{w}) {U : C} (S : Sieve U) : Prop :=
  ∃ (n : ℕ) (V : Fin n → C) (f : ∀ i, V i ⟶ U),
    (∀ i, IsCompactProbe T (V i)) ∧ (∀ i, S (f i)) ∧
      ∀ x : T.obj U, ∃ i, x ∈ Set.range (T.map (f i))

private def CoversCompactProbes (T : C ⥤ TopCat.{w}) {U : C} (S : Sieve U) : Prop :=
  ∀ ⦃V : C⦄ (g : V ⟶ U), IsCompactProbe T V → HasFiniteCompactCover T (S.pullback g)

private theorem HasFiniteCompactCover.of_pullback_iso (T : C ⥤ TopCat.{w}) {U V : C}
    (e : V ≅ U) {S : Sieve U} (h : HasFiniteCompactCover T (S.pullback e.hom)) :
    HasFiniteCompactCover T S := by
  obtain ⟨n, W, f, hW, hf, hsurj⟩ := h
  refine ⟨n, W, fun i => f i ≫ e.hom, hW, hf, ?_⟩
  intro x
  obtain ⟨y, rfl⟩ := (TopCat.homeoOfIso (T.mapIso e)).surjective x
  obtain ⟨i, z, rfl⟩ := hsurj y
  exact ⟨i, z, by rw [Functor.map_comp]; rfl⟩

private theorem hasFiniteCompactCover_functorPullback_iff (F : C ⥤ D)
    [F.IsEquivalence] (T : D ⥤ TopCat.{w}) {U : C} (S : Sieve (F.obj U)) :
    HasFiniteCompactCover (F ⋙ T) (S.functorPullback F) ↔ HasFiniteCompactCover T S := by
  constructor
  · rintro ⟨n, V, f, hV, hf, hsurj⟩
    exact ⟨n, fun i => F.obj (V i), fun i => F.map (f i), hV, hf, hsurj⟩
  · rintro ⟨n, V, f, hV, hf, hsurj⟩
    let W (i : Fin n) := F.objPreimage (V i)
    let e (i : Fin n) := F.objObjPreimageIso (V i)
    let g (i : Fin n) : W i ⟶ U := F.preimage ((e i).hom ≫ f i)
    have hg (i : Fin n) : F.map (g i) = (e i).hom ≫ f i := F.map_preimage _
    refine ⟨n, W, g, fun i => (hV i).of_iso T (e i).symm, ?_, ?_⟩
    · intro i
      change S (F.map (g i))
      rw [hg]
      exact S.downward_closed (hf i) _
    · intro x
      obtain ⟨i, y, hy⟩ := hsurj x
      obtain ⟨z, rfl⟩ := (TopCat.homeoOfIso (T.mapIso (e i))).surjective y
      refine ⟨i, z, ?_⟩
      change T.map (F.map (g i)) z = x
      rw [hg, Functor.map_comp]
      exact hy

private theorem coversCompactProbes_functorPullback_iff (F : C ⥤ D)
    [F.IsEquivalence] (T : D ⥤ TopCat.{w}) {U : C} (S : Sieve (F.obj U)) :
    CoversCompactProbes (F ⋙ T) (S.functorPullback F) ↔ CoversCompactProbes T S := by
  constructor
  · intro h V g hV
    let e := F.objObjPreimageIso V
    let b := F.preimage (e.hom ≫ g)
    have hb : F.map b = e.hom ≫ g := F.map_preimage _
    have h' := h b (hV.of_iso T e.symm)
    rw [← Sieve.functorPullback_pullback F] at h'
    have hc := (hasFiniteCompactCover_functorPullback_iff F T _).mp h'
    rw [hb, Sieve.pullback_comp] at hc
    exact hc.of_pullback_iso T e
  · intro h V b hV
    rw [← Sieve.functorPullback_pullback F]
    exact (hasFiniteCompactCover_functorPullback_iff F T _).mpr (h (F.map b) hV)

private theorem isDenseSubsite_of_compactProbes (F : C ⥤ D)
    [F.IsEquivalence] (T : D ⥤ TopCat.{w}) (J : GrothendieckTopology C)
    (L : GrothendieckTopology D)
    (hJ : ∀ {U : C} {S : Sieve U}, S ∈ J U ↔ CoversCompactProbes (F ⋙ T) S)
    (hL : ∀ {V : D} {S : Sieve V}, S ∈ L V ↔ CoversCompactProbes T S) :
    F.IsDenseSubsite J L where
  functorPushforward_mem_iff {U S} := by
    rw [hL, hJ, ← coversCompactProbes_functorPullback_iff F T,
      Sieve.functorPullback_functorPushforward_eq]

/-- The inverse of an equivalence exhibiting a dense subsite also exhibits
a dense subsite. -/
theorem denseSubsite_inverse_of_equivalence (e : C ≌ D)
    (J : GrothendieckTopology C) (L : GrothendieckTopology D)
    [e.functor.IsDenseSubsite J L] : e.inverse.IsDenseSubsite L J where
  functorPushforward_mem_iff {U S} := by
    have h : (S.functorPushforward e.inverse).functorPushforward e.functor =
        S.pullback (e.counit.app U) :=
      Sieve.functorPushforward_equivalence_eq_pullback e.symm S
    rw [← e.functor.functorPushforward_mem_iff J L, h,
      GrothendieckTopology.pullback_mem_iff_of_isIso]
    rfl

private theorem finiteCompactRefinements_of_equivalence (F : C ⥤ D)
    (J : GrothendieckTopology C) (L : GrothendieckTopology D)
    [F.IsEquivalence] [F.IsDenseSubsite J L] (T : C ⥤ TopCat.{w}) (T' : D ⥤ TopCat.{w})
    (a : F ⋙ T' ≅ T)
    (href : ∀ ⦃U : C⦄, IsCompactProbe T U → ∀ ⦃S : Sieve U⦄, S ∈ J U →
      ∃ (n : ℕ) (V : Fin n → C) (f : ∀ i, V i ⟶ U),
        (∀ i, IsCompactProbe T (V i)) ∧ (∀ i, S (f i)) ∧ Sieve.ofArrows V f ∈ J U)
    {U : D} (hU : IsCompactProbe T' U) {S : Sieve U} (hS : S ∈ L U) :
    ∃ (n : ℕ) (V : Fin n → D) (f : ∀ i, V i ⟶ U),
      (∀ i, IsCompactProbe T' (V i)) ∧ (∀ i, S (f i)) ∧ Sieve.ofArrows V f ∈ L U := by
  let e := F.objObjPreimageIso U
  have hc : IsCompactProbe T (F.objPreimage U) :=
    compactHausdorff_of_iso (a.app _) (hU.of_iso T' e.symm)
  have hs := F.cover_lift J L (L.pullback_stable e.hom hS)
  obtain ⟨n, V, f, hV, hf, hcov⟩ := href hc hs
  refine ⟨n, fun i => F.obj (V i), fun i => F.map (f i) ≫ e.hom, fun i => ?_, hf, ?_⟩
  · exact compactHausdorff_of_iso ((a.app (V i)).symm) (hV i)
  · have h := (Functor.functorPushforward_mem_iff J L F).mpr hcov
    rw [Sieve.functorPushforward_ofArrows] at h
    simpa only [Sieve.pullback_ofArrows_of_iso, Iso.symm_inv] using L.pullback_stable e.symm.hom h

end CompactProbes

section EtaleCoverings

variable {C D : Type*} [Category* C] [Category* D]

private theorem map_mem_jointlySurjectivePrecoverage (F : C ⥤ D)
    (P : C ⥤ Type w) (Q : D ⥤ Type w) (a : F ⋙ Q ≅ P) {U : C} {R : Presieve U}
    (hR : R ∈ Types.jointlySurjectivePrecoverage.comap P U) :
    R.map F ∈ Types.jointlySurjectivePrecoverage.comap Q (F.obj U) := by
  rw [Presieve.mem_comap_jointlySurjectivePrecoverage_iff] at hR ⊢
  intro x
  obtain ⟨V, f, hf, y, hy⟩ := hR (a.hom.app U x)
  refine ⟨F.obj V, F.map f, Presieve.map.of hf, a.inv.app V y, ?_⟩
  calc
    Q.map (F.map f) (a.inv.app V y) = a.inv.app U (P.map f y) :=
      ConcreteCategory.congr_hom (a.inv.naturality f).symm y
    _ = x := by
      rw [hy]
      exact ConcreteCategory.congr_hom (a.hom_inv_id_app U) x

private theorem isDenseSubsite_jointlySurjective (e : C ≌ D)
    (P : C ⥤ Type w) (Q : D ⥤ Type w) (a : e.functor ⋙ Q ≅ P) :
    e.functor.IsDenseSubsite (Types.jointlySurjectivePrecoverage.comap P).toGrothendieck
      (Types.jointlySurjectivePrecoverage.comap Q).toGrothendieck := by
  let J := Types.jointlySurjectivePrecoverage.comap P
  let L := Types.jointlySurjectivePrecoverage.comap Q
  let b : e.inverse ⋙ P ≅ Q :=
    Functor.isoWhiskerLeft e.inverse a.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e.counitIso Q ≪≫ Functor.leftUnitor Q
  let _ : e.functor.IsCocontinuous J.toGrothendieck L.toGrothendieck :=
    isCocontinuous_toGrothendieck_of_equivalence e J L
      (map_mem_jointlySurjectivePrecoverage e.inverse Q P b)
  let _ : e.inverse.IsCocontinuous L.toGrothendieck J.toGrothendieck :=
    isCocontinuous_toGrothendieck_of_equivalence e.symm L J
      (map_mem_jointlySurjectivePrecoverage e.functor P Q a)
  exact e.isDenseSubsite_functor_of_isCocontinuous _ _

end EtaleCoverings

variable {K : CompleteUltrametricField.{u}} (X : K.CompatibleAnalyticCategory.{u, v})

/-- Étale topology in the fixed-field compatible presentation. -/
abbrev fixedFieldEtaleTopology := (fixedFieldEtalePrecoverage X).toGrothendieck

private abbrev saturatedBase :=
  (localizedSaturationFunctor (K := K.carrier)).obj X

/-- The compact-probe topology transported to the fixed-field compatible tests. -/
def fixedFieldCompactProbeTopology : GrothendieckTopology (FixedFieldQuasiEtaleSite X) :=
  (fixedFieldSaturationOver X quasiEtale).inducedTopology
    (compactProbeQuasiEtaleTopology (saturatedBase X))

theorem fixedFieldSaturationQuasiEtale_isDenseSubsite :
    (fixedFieldSaturationOver X quasiEtale).IsDenseSubsite
      (fixedFieldCompactProbeTopology X) (compactProbeQuasiEtaleTopology (saturatedBase X)) := by
  let _ : (fixedFieldSaturationOver X quasiEtale).IsEquivalence := {}
  unfold fixedFieldCompactProbeTopology
  infer_instance

private theorem mem_fixedFieldCompactProbeTopology {U : FixedFieldQuasiEtaleSite X}
    {S : Sieve U} :
    S ∈ fixedFieldCompactProbeTopology X U ↔
      CoversCompactProbes (fixedFieldSiteSpaces X _) S := by
  let F := fixedFieldSaturationOver X quasiEtale
  let _ : F.IsEquivalence := {}
  let T := MorphismProperty.Over.forget quasiEtale ⊤ (saturatedBase X) ⋙
    Over.forget (saturatedBase X) ⋙ localizedSpaceFunctor
  have hT : F ⋙ T = fixedFieldSiteSpaces X _ := fixedFieldSaturationOver_spaces X quasiEtale
  rw [fixedFieldCompactProbeTopology, Functor.mem_inducedTopology_iff_of_isCoverDense, ← hT]
  change CoversCompactProbes T (S.functorPushforward F) ↔ CoversCompactProbes (F ⋙ T) S
  rw [← coversCompactProbes_functorPullback_iff F T, Sieve.functorPullback_functorPushforward_eq]

/-- The inclusion of fixed-field quasi-étale tests preserves and reflects the
compact-probe coverings. -/
theorem fixedFieldQuasiEtaleInclusion_isDenseSubsite
    (h : GroundFieldExtensionEtaleStatement.{u, u, max u v}) :
    (fixedFieldQuasiEtaleInclusion X).IsDenseSubsite (fixedFieldCompactProbeTopology X)
      (varyingFieldQuasiEtaleTopology (withField K X)) := by
  let _ := fixedFieldQuasiEtaleInclusion_essSurj X h
  let _ : (fixedFieldQuasiEtaleInclusion X).IsEquivalence := {}
  apply isDenseSubsite_of_compactProbes _ (varyingFieldQuasiEtaleSpaces (withField K X))
  · intro U S
    rw [fixedFieldQuasiEtaleInclusion_spaces]
    exact mem_fixedFieldCompactProbeTopology X
  · intros
    rfl

/-- A covering sieve on a compact varying-field test has a finite compact
refinement which itself covers. -/
theorem varyingFieldQuasiEtaleCompactRefinements (Y : SpaceOverField.{u, v})
    (h : GroundFieldExtensionEtaleStatement.{u, u, max u v})
    {U : VaryingFieldQuasiEtaleSite Y} (hU : IsCompactHausdorff U.left)
    {S : Sieve U} (hS : S ∈ varyingFieldQuasiEtaleTopology Y U) :
    ∃ (n : ℕ) (V : Fin n → VaryingFieldQuasiEtaleSite Y) (f : ∀ i, V i ⟶ U),
      (∀ i, IsCompactHausdorff (V i).left) ∧ (∀ i, S (f i)) ∧
        Sieve.ofArrows V f ∈ varyingFieldQuasiEtaleTopology Y U := by
  let X := Y.space
  let K := Y.field
  let F := fixedFieldSaturationOver X quasiEtale
  let _ : F.IsEquivalence := {}
  let e := F.asEquivalence
  let L := fixedFieldCompactProbeTopology X
  let J := compactProbeQuasiEtaleTopology (saturatedBase X)
  let _ : e.functor.IsDenseSubsite L J := fixedFieldSaturationQuasiEtale_isDenseSubsite X
  let _ := denseSubsite_inverse_of_equivalence e L J
  let T := MorphismProperty.Over.forget quasiEtale ⊤ (saturatedBase X) ⋙
    Over.forget (saturatedBase X) ⋙ localizedSpaceFunctor
  let T' := fixedFieldSiteSpaces X
    (quasiEtale.inverseImage (localizedSaturationFunctor (K := K.carrier)))
  let a : e.inverse ⋙ T' ≅ T :=
    Functor.isoWhiskerLeft e.inverse (eqToIso (fixedFieldSaturationOver_spaces X quasiEtale)).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e.counitIso T ≪≫ Functor.leftUnitor T
  let _ := fixedFieldQuasiEtaleInclusion_essSurj X h
  let _ : (fixedFieldQuasiEtaleInclusion X).IsEquivalence := {}
  let _ := fixedFieldQuasiEtaleInclusion_isDenseSubsite X h
  exact finiteCompactRefinements_of_equivalence (fixedFieldQuasiEtaleInclusion X)
    L (varyingFieldQuasiEtaleTopology Y) T' (varyingFieldQuasiEtaleSpaces Y)
    (eqToIso (fixedFieldQuasiEtaleInclusion_spaces (X := X)))
    (fun _ hC _ hT => finiteCompactRefinements_of_equivalence e.inverse J L T T' a
      (fun _ hV _ hR => compactProbeQuasiEtaleCompactRefinements K.carrier
        (saturatedBase X) hV hR) hC hT) hU hS

theorem fixedFieldSaturationEtale_isDenseSubsite :
    (fixedFieldSaturationOver X etale).IsDenseSubsite
      (fixedFieldEtaleTopology X) (etaleTopology (saturatedBase X)) := by
  let F := fixedFieldSaturationOver X etale
  let _ : F.IsEquivalence := {}
  apply isDenseSubsite_jointlySurjective F.asEquivalence
    (fixedFieldEtalePoints X) (EtaleSite.points (saturatedBase X))
  exact eqToIso (congrArg (· ⋙ forget TopCat) (fixedFieldSaturationOver_spaces X etale))

/-- The fixed-field étale inclusion preserves and reflects the topology
generated by jointly surjective families. -/
theorem fixedFieldEtaleInclusion_isDenseSubsite
    (h : GroundFieldExtensionEtaleStatement.{u, u, max u v}) :
    (fixedFieldEtaleInclusion X).IsDenseSubsite (fixedFieldEtaleTopology X)
      (varyingFieldEtaleTopology (withField K X)) := by
  let F := fixedFieldEtaleInclusion X
  let _ := fixedFieldEtaleInclusion_essSurj X h
  let _ : F.IsEquivalence := {}
  exact isDenseSubsite_jointlySurjective F.asEquivalence
    (fixedFieldEtalePoints X) (varyingFieldEtalePoints (withField K X))
    (eqToIso (fixedFieldEtaleInclusion_points (X := X)))

/-- The fixed-field and varying-field étale sites are equivalent under
preservation of étaleness by scalar extension. -/
theorem fixedFieldEtaleComparison_of_groundFieldExtensionEtale
    (h : GroundFieldExtensionEtaleStatement.{u, u, max u v}) :
    FixedFieldEtaleComparisonStatement.{u, v} := by
  intro K X
  let _ := fixedFieldEtaleInclusion_essSurj X h
  let _ := fixedFieldEtaleInclusion_isDenseSubsite X h
  exact ⟨{}, inferInstance, inferInstance⟩

end Langlands.Analytic.SpaceOverField
