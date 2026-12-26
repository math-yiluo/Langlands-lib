import Langlands.Geometry.Building.CharacterMoyPrasadTopologyStatement
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadLeftContinuity
import Langlands.Geometry.Building.KPMinimalCongruentLocalProperties
import Langlands.Geometry.Building.TorusFiltration.ZeroPlusProof
import Langlands.Geometry.Building.KPMoyPrasadModelDescent
import Langlands.Geometry.Building.KPUnramifiedLiftParahoricDescent
import Langlands.Geometry.Building.KPLocalMoyPrasadGroupPropertiesProof
import Langlands.BruhatTits.IntegralModels.MinimalCongruentDepthZeroRadical
import Langlands.BruhatTits.IntegralModels.UnramifiedQuotientBaseChange
import Langlands.BruhatTits.IntegralModels.PositiveProP
import Langlands.BruhatTits.IntegralModels.ReductiveQuotientExistence
import Langlands.GroupScheme.RelativeIdentityComponent.GeometricallyConnected
import Langlands.GroupScheme.IntegralModel.LocalIntegralSeparation
import Langlands.GroupScheme.IntegralModel.LocalCompactPoints
import Langlands.GroupTheory.ProPCompactSubgroups
import Langlands.Geometry.Building.KPCharacterMoyPrasad

/-! # Compact openness, jumps and the zero-plus kernel for the classical filtration -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology Filter Set
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable Langlands.BruhatTits.IntegralModels
open Langlands.AlgebraicGeometry.PointTopology Langlands.Cohomology

namespace Langlands.Geometry.Building

namespace HasMoyPrasadTopology

variable {A : Type u} [Group A] {J Jplus : ℝ≥0 → Subgroup A}

/-- A jump cannot lie in the interior of a constant interval. Compactness of the
bounded depth interval therefore gives a finite set of possible jumps. -/
theorem finite_jumps_of_local_constancy (hJ : Antitone J)
    (hmem : ∀ (r : ℝ≥0) (g : A), g ∈ Jplus r ↔ ∃ s > r, g ∈ J s)
    (hright : ∀ r, ∃ t > r, ∀ s, r < s → s ≤ t → J s = Jplus r)
    (hleft : ∀ r, 0 < r → ∃ t < r, ∀ s, t < s → s ≤ r → J s = J r)
    (b : ℝ≥0) : {r | r ≤ b ∧ J r ≠ Jplus r}.Finite := by
  have heq {s t} (hst : s < t) (h : J s = J t) : J s = Jplus s := by
    apply le_antisymm
    · exact fun g hg => (hmem s g).mpr ⟨t, hst, h.le hg⟩
    · intro g hg
      obtain ⟨u, hu, hgu⟩ := (hmem s g).mp hg
      exact hJ hu.le hgu
  let U := fun r : ℝ≥0 => {s | J s ≠ Jplus s → s = r}
  have hU (r : ℝ≥0) : U r ∈ 𝓝 r := by
    obtain ⟨t, ht, hc⟩ := hright r
    have hne (s : ℝ≥0) (hrs : r < s) (hst : s < t) : J s = Jplus s :=
      heq hst ((hc s hrs hst.le).trans (hc t ht le_rfl).symm)
    rcases eq_zero_or_pos r with rfl | hr
    · refine mem_of_superset (Iio_mem_nhds ht) fun s hs hj => ?_
      exact le_antisymm (le_of_not_gt fun h => hj (hne s h hs)) zero_le
    obtain ⟨a, ha, hc'⟩ := hleft r hr
    refine mem_of_superset (Ioo_mem_nhds ha ht) fun s hs hj => ?_
    exact le_antisymm (le_of_not_gt fun h => hj (hne s h hs.2))
      (le_of_not_gt fun h => hj (heq h (hc' s hs.1 h.le)))
  obtain ⟨S, -, hS⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := b)).elim_nhds_subcover U
    (fun r _ => hU r)
  apply S.finite_toSet.subset
  rintro s ⟨hs, hj⟩
  obtain ⟨r, hr, hsr⟩ := mem_iUnion₂.mp (hS (show s ∈ Icc 0 b from ⟨zero_le, hs⟩))
  have he : s = r := hsr hj
  rwa [he]

variable [TopologicalSpace A] [IsTopologicalGroup A]

/-- A decreasing separated family of open subgroups inside a compact zero term.
The strict union is attained by compactness, and its pro-`p` property at zero
passes to every positive group. -/
theorem of_compact_zero {p : ℕ} (hJ : Antitone J)
    (hmem : ∀ (r : ℝ≥0) (g : A), g ∈ Jplus r ↔ ∃ s > r, g ∈ J s)
    (hopen : ∀ r, IsOpen (J r : Set A)) (hc : IsCompact (J 0 : Set A))
    (hsep : ⨅ r, J r = ⊥)
    (hleft : ∀ r, 0 < r → ∃ t < r, ∀ s, t < s → s ≤ r → J s = J r)
    (hn : ∀ r, ((J r).subgroupOf (J 0)).Normal)
    (hp : IsProPSubgroup p (Jplus 0)) : HasMoyPrasadTopology p J Jplus := by
  have hle (r : ℝ≥0) : Jplus r ≤ J r := by
    intro g hg
    obtain ⟨s, hs, hgs⟩ := (hmem r g).mp hg
    exact hJ hs.le hgs
  have hlt {r s : ℝ≥0} (hrs : r < s) : J s ≤ Jplus r :=
    fun g hg => (hmem r g).mpr ⟨s, hrs, hg⟩
  have ha : Antitone Jplus := by
    intro r s hrs g hg
    obtain ⟨t, ht, hgt⟩ := (hmem s g).mp hg
    exact hlt (hrs.trans_lt ht) hgt
  have ho (r) : IsOpen (Jplus r : Set A) := by
    obtain ⟨t, ht⟩ := exists_gt r
    exact Subgroup.isOpen_mono (hlt ht) (hopen t)
  have hclosed (r) := (J r).isClosed_of_isOpen (hopen r)
  have hcompact (r) : IsCompact (J r : Set A) :=
    hc.of_isClosed_subset (hclosed r) (hJ zero_le)
  have hcp (r) : IsCompact (Jplus r : Set A) :=
    (hcompact r).of_isClosed_subset ((Jplus r).isClosed_of_isOpen (ho r)) (hle r)
  have hright (r) : ∃ t > r, ∀ s, r < s → s ≤ t → J s = Jplus r := by
    have : Nonempty (Ioi r) := by
      obtain ⟨t, ht⟩ := exists_gt r
      exact ⟨⟨t, ht⟩⟩
    obtain ⟨t, ht⟩ := (hcp r).elim_directed_cover (fun s : Ioi r => (J s : Set A))
      (fun s => hopen s) (by
        intro g hg
        obtain ⟨s, hs, hgs⟩ := (hmem r g).mp hg
        exact mem_iUnion.mpr ⟨⟨s, hs⟩, hgs⟩) (by
          intro s t
          exact ⟨⟨min s.val t.val, mem_Ioi.mpr (lt_min (mem_Ioi.mp s.2) (mem_Ioi.mp t.2))⟩,
            hJ (min_le_left _ _), hJ (min_le_right _ _)⟩)
    exact ⟨t, t.2, fun s hrs hst => le_antisymm (hlt hrs) ((show Jplus r ≤ J t from ht).trans
      (hJ hst))⟩
  have hb : (𝓝 (1 : A)).HasBasis (fun _ : ℝ≥0 => True) (fun r => (J r : Set A)) := by
    apply hasBasis_iff.mpr
    intro W
    constructor
    · intro hW
      have hW' : W ∈ 𝓝ˢ (⋂ r, (J r : Set A)) := by
        rw [← Subgroup.coe_iInf, hsep, Subgroup.coe_bot, nhdsSet_singleton]
        exact hW
      obtain ⟨r, hr⟩ := exists_subset_nhds_of_isCompact'
        (fun a b => ⟨max a b, hJ (le_max_left _ _), hJ (le_max_right _ _)⟩)
        hcompact hclosed hW'
      exact ⟨r, trivial, hr⟩
    · rintro ⟨r, -, hr⟩
      exact mem_of_superset ((hopen r).mem_nhds (J r).one_mem) hr
  refine ⟨hJ, ha, hmem, hopen, hcompact, ho, hcp, hb, ?_,
    finite_jumps_of_local_constancy hJ hmem hright hleft, hright, hleft, hn, ?_,
    fun r hr => hp.of_compact_le (hlt hr) (hcompact r),
    fun r => hp.of_compact_le (ha zero_le) (hcp r)⟩
  · apply hasBasis_iff.mpr
    intro W
    constructor
    · intro hW
      obtain ⟨r, -, hr⟩ := hb.mem_iff.mp hW
      exact ⟨r, trivial, Set.Subset.trans (hle r) hr⟩
    · rintro ⟨r, -, hr⟩
      exact mem_of_superset ((ho r).mem_nhds (Jplus r).one_mem) hr
  · intro r
    obtain ⟨t, ht, he⟩ := hright r
    rw [← he t ht le_rfl]
    exact hn t

end HasMoyPrasadTopology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

section Tori

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))))
  [IsAffine T.X.left] (hT : IsTorus T.toGrp)

/-- The character tests are pulled back from an induced torus, whose standard
filtration agrees with the minimal congruent one. -/
theorem localTorusFiltration_exists_left_const {r : ℝ≥0} (hr : 0 < r) :
    ∃ s < r, ∀ u : ℝ≥0, s < u → u ≤ r →
      localTorusFiltration F T hT u = localTorusFiltration F T hT r := by
  obtain ⟨S, hS, hA, i, hi⟩ :=
    exists_inducedTorus_localGeometricCharacterCongruence_eq_comap F T hT
  let : IsAffine S.X.left := hA
  obtain ⟨s, hs, hc⟩ := minimalCongruentPoints_exists_left_const F S hS.isTorus hr
  refine ⟨s, hs, fun u hsu hur => ?_⟩
  have hu : 0 < u := lt_of_le_of_lt zero_le hsu
  have he := hc u hsu hur
  rw [minimalCongruentPoints_eq_localTorusFiltration_of_induced F S hS,
      minimalCongruentPoints_eq_localTorusFiltration_of_induced F S hS] at he
  let L := localTorusSplittingData F T hT
  rw [localTorusFiltration_eq_of_splitting F L.L T hT L.splits,
    localTorusFiltrationAtSplitting, localTorusFiltrationAtSplitting,
    ite_eq_right hu.ne', ite_eq_right hr.ne', hi u hu, hi r hr, he]

/-- A positive character depth lies in the minimal congruent union, with a
possibly different positive depth for each element. -/
theorem exists_minimalCongruentPoints_of_localTorusFiltration {r : ℝ≥0} (hr : 0 < r)
    {z : rationalPoints T.toGrp} (hz : z ∈ localTorusFiltration F T hT r) :
    ∃ s : Ioi (0 : ℝ≥0), z ∈ minimalCongruentPoints F T hT s := by
  apply mem_iUnion.mp (show z ∈ minimalCongruentPlus F T hT 0 from ?_)
  rw [(minimalCongruentZeroPlus F T hT).1, connectedNeronModel_integralPoints]
  exact ⟨localTorusFiltration_antitone F T hT zero_le hz, mem_iUnion.mpr ⟨⟨r, hr⟩, hz⟩⟩

end Tori

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))} [IsAffineHom H.X.hom]
  (B : BuildingData F H) (hT : IsTorus B.centralizer.Z) (x : B.Apartment)

/-- Both the torus and sharp parts are constant immediately to the left. -/
theorem moyPrasad_exists_left_const {r : ℝ≥0} (hr : 0 < r) :
    ∃ s < r, ∀ u : ℝ≥0, s < u → u ≤ r → B.moyPrasad hT x u = B.moyPrasad hT x r := by
  obtain ⟨a, ha, h₁⟩ := localTorusFiltration_exists_left_const F (B.centralizerTorus hT) hT hr
  obtain ⟨b, hb, h₂⟩ := IntegerValuationBuildingData.sharpFiltration_exists_left_const B x r
  refine ⟨max a ⟨max b 0, le_max_right _ _⟩, max_lt ha ?_, fun u hsu hur => ?_⟩
  · change max b 0 < (r : ℝ)
    exact max_lt hb (by exact_mod_cast hr)
  have hau : a < u := (le_max_left _ _).trans_lt hsu
  have hbu : b < (u : ℝ) := by
    have h : max b 0 < (u : ℝ) := (le_max_right a _).trans_lt hsu
    exact (le_max_left _ _).trans_lt h
  rw [B.moyPrasad_eq_sup, B.moyPrasad_eq_sup, h₂ u hbu (by exact_mod_cast hur)]
  unfold centralizerTorusImage centralizerTorusFiltration
  rw [h₁ u hau hur]

/-- Agreement at zero-plus requires only agreement of the torus unions. -/
theorem iSup_moyPrasad_eq_minimalCongruentMoyPrasadPlus_zero :
    (⨆ (s : ℝ≥0) (_ : 0 < s), B.moyPrasad hT x s) =
      B.minimalCongruentMoyPrasadPlus hT x 0 := by
  refine le_antisymm (iSup₂_le fun r hr => ?_) (iSup₂_mono fun r _ =>
    B.minimalCongruentMoyPrasad_le_moyPrasad hT x r)
  rw [B.moyPrasad_eq_sup]
  apply sup_le
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨s, hs⟩ := exists_minimalCongruentPoints_of_localTorusFiltration F
      (B.centralizerTorus hT) hT hr hz
    apply B.minimalCongruentMoyPrasad_le_minimalCongruentMoyPrasadPlus hT x s.2
    exact (show (B.minimalCongruentTorusFiltration hT s).map
      (rationalPoints.map B.centralizer.j) ≤ B.minimalCongruentMoyPrasad hT x s from
      le_sup_left) ⟨z, hs, rfl⟩
  · exact le_trans le_sup_right
      (B.minimalCongruentMoyPrasad_le_minimalCongruentMoyPrasadPlus hT x hr)

end MaximalUnramified.BuildingData

section Descent

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {P : ParahoricBuildingData G} {t : P.UnramifiedComparisonTorus}
  (L : t.ApartmentLift) (x : P.Apartment)

private instance topologyProofAffineHom :
    IsAffineHom (baseChanged F (UnramifiedClosure F) G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (baseMap F (UnramifiedClosure F)))
  infer_instance

private theorem exists_character_zero_model :
    ∃ (D : RelativeComponentModelData ↥𝒪[F] F G) (Q : SpecialFibreQuotientData D),
      D.neutral.baseChangeUnramified.integralPoints =
        L.buildingData.moyPrasad L.centralizer_isTorus (L.e x) 0 ∧ Q.IsReductiveQuotient := by
  obtain ⟨M, hM, hconn, hpts⟩ := L.exists_minimalCongruentMoyPrasadModel x 0
  let D : RelativeComponentModelData ↥𝒪[F] F G :=
    { full := M
      neutral := M
      full_smooth := hM
      neutral_smooth := hM
      neutral_connectedFibres := M.hasConnectedFibres_of_geometricallyConnected hconn
      inclusion := { hom := 𝟙 M.group, generic_comm := by simp }
      isRelativeComponent :=
        @isRelativeIdentityComponent_id_of_geometricallyConnected _ M.group hconn }
  obtain ⟨Q, hQ⟩ := SpecialFibreQuotientData.exists_isReductiveQuotient D
  exact ⟨D, Q, hpts.trans (L.buildingData.minimalCongruentMoyPrasad_zero
    L.centralizer_isTorus (L.e x)), hQ⟩

private theorem positivePoints_eq_strict_zero
    (D : RelativeComponentModelData ↥𝒪[F] F G) (Q : SpecialFibreQuotientData D)
    (hpts : D.neutral.baseChangeUnramified.integralPoints =
      L.buildingData.moyPrasad L.centralizer_isTorus (L.e x) 0)
    (hQ : Q.IsReductiveQuotient) :
    Q.positivePoints = (⨆ (s : ℝ≥0) (_ : 0 < s),
      L.buildingData.moyPrasad L.centralizer_isTorus (L.e x) s).comap
        (rationalExtend F (UnramifiedClosure F) G) := by
  rw [← L.buildingData.minimalCongruentMoyPrasad_zero L.centralizer_isTorus (L.e x)] at hpts
  have hQB := Q.isReductiveQuotient_unramifiedBaseChange hQ
  let : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
    Valuation.HasExtension.instAlgebraInteger
      (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
  let : IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
    Valuation.HasExtension.instIsScalarTowerInteger
      (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)
  have hSmooth : D.neutral.baseChangeUnramified.IsSmooth :=
    D.neutral.isSmooth_baseChange (fixedFieldIntegers F) (inertiaFixedField F) D.neutral_smooth
  have he : Q.unramifiedBaseChange.positivePoints =
      L.buildingData.minimalCongruentMoyPrasadPlus L.centralizer_isTorus (L.e x) 0 :=
    radicalPreimage_eq_minimalCongruentMoyPrasadPlus_zero L.buildingData
      L.centralizer_isTorus (L.e x) D.neutral.baseChangeUnramified hSmooth hpts
      Q.unramifiedBaseChange.radicalInclusion hQB.1
  ext g
  rw [Q.mem_positivePoints_iff_unramifiedBaseChange hQ g, he,
    L.buildingData.iSup_moyPrasad_eq_minimalCongruentMoyPrasadPlus_zero
      L.centralizer_isTorus (L.e x)]
  rfl

end Descent

/-- The character-defined groups have the asserted topology and jumps, and their
zero-plus group is the kernel of reduction to the reductive quotient. -/
theorem characterMoyPrasadTopology : CharacterMoyPrasadTopologyStatement.{u} := by
  intro F _ _ _ _ G _ P hP t L x
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let : Smooth G.X.hom := P.isConnectedReductive.smooth
  let : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  let U := L.buildingData.moyPrasad L.centralizer_isTorus (L.e x)
  let extK := rationalExtend F (UnramifiedClosure F) G
  let J := fun r => (U r).comap extK
  let Jplus := fun r => (⨆ (s : ℝ≥0) (_ : r < s), U s).comap extK
  have hU : Antitone U := L.buildingData.moyPrasad_antitone L.centralizer_isTorus (L.e x)
  have hJ : Antitone J := fun _ _ h => Subgroup.comap_mono (hU h)
  have hex := exists_character_zero_model L x
  have he (D : RelativeComponentModelData ↥𝒪[F] F G)
      (hD : D.neutral.baseChangeUnramified.integralPoints = U 0) :
      D.neutral.integralPoints = J 0 := by
    rw [D.neutral.integralPoints_eq_comap_baseChangeUnramified, hD]
  refine ⟨L.comap_moyPrasad_zero hP x, ?_, hex, ?_⟩
  · obtain ⟨D, Q, hD, hQ⟩ := hex
    have hprops := MaximalUnramified.localMoyPrasadGroupProperties F _
      L.buildingData L.centralizer_isTorus
    refine HasMoyPrasadTopology.of_compact_zero (J := J) (Jplus := Jplus) hJ
      (fun r g => ParahoricBuildingData.mem_iSup_depth_gt hU (r := r) (g := extK g)) ?_ ?_ ?_ ?_ ?_ ?_
    · intro r
      obtain ⟨M, _, _, hpts⟩ := L.exists_minimalCongruentMoyPrasadModel x r
      apply Subgroup.isOpen_mono _ M.isOpen_integralPoints_localField
      rw [M.integralPoints_eq_comap_baseChangeUnramified, hpts]
      exact Subgroup.comap_mono
        (L.buildingData.minimalCongruentMoyPrasad_le_moyPrasad L.centralizer_isTorus (L.e x) r)
    · rw [← he D hD]
      exact D.neutral.isCompact_integralPoints_localField
    · apply eq_bot_iff.mpr
      intro g hg
      have h : extK g ∈ ⨅ r, U r := Subgroup.mem_iInf.mpr fun r => Subgroup.mem_iInf.mp hg r
      have hsep : ⨅ r, U r = ⊥ := hprops.2.2.2.2.2.2.2 (L.e x)
      rw [hsep, Subgroup.mem_bot] at h
      exact Subgroup.mem_bot.mpr (rationalExtend_injective_of_isAffine F (UnramifiedClosure F) G
        (h.trans (map_one extK).symm))
    · intro r hr
      obtain ⟨a, ha, hc⟩ := L.buildingData.moyPrasad_exists_left_const
        L.centralizer_isTorus (L.e x) hr
      exact ⟨a, ha, fun s hs hsr => congrArg (Subgroup.comap extK) (hc s hs hsr)⟩
    · intro r
      apply (Subgroup.normal_subgroupOf_iff_le_normalizer (hJ (show 0 ≤ r from zero_le))).mpr
      intro g hg
      apply Subgroup.mem_normalizer_iff.mpr
      intro z
      change extK z ∈ U r ↔ extK (g * z * g⁻¹) ∈ U r
      rw [map_mul, map_mul, map_inv]
      exact Subgroup.mem_normalizer_iff.mp (hprops.1 (L.e x) r (show extK g ∈ U 0 from hg)) (extK z)
    · have hp : Q.positivePoints = Jplus 0 := positivePoints_eq_strict_zero L x D Q hD hQ
      rw [← hp]
      exact Q.localField_isProP_positivePoints hQ.1
  · intro D Q hD hQ
    have hp : Q.positivePoints = Jplus 0 := positivePoints_eq_strict_zero L x D Q hD hQ
    refine ⟨he D hD, hp, ?_⟩
    rw [Q.ker_parahoricReduction hQ.2.1, hp]

end Langlands.Geometry.Building
