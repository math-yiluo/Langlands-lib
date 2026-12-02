import Langlands.Geometry.Building.KPMoyPrasadLieGradedStatements
import Langlands.Geometry.Building.KPMoyPrasadModelComparison
import Langlands.Geometry.Building.KPMoyPrasadUnramifiedCongruenceProof
import Langlands.Geometry.Building.KPMoyPrasadUnramifiedKernelProof
import Langlands.Geometry.Building.KPMoyPrasadUnramifiedRadicalProof
import Langlands.BruhatTits.IntegralModels.SpecialFibreImagePoints
import Langlands.BruhatTits.IntegralModels.UnramifiedQuotientBaseChange
import Langlands.GroupScheme.Absolute.BorelExistenceCoordinates
import Langlands.GroupScheme.Absolute.RationalSubgroupContainment
import Langlands.GroupScheme.Dilatation.CongruenceModelBaseChangeProof
import Langlands.GroupScheme.Dilatation.StructureProof
import Langlands.GroupScheme.IntegralModel.CongruenceModelLieLatticeProof
import Langlands.GroupScheme.IntegralModel.UnramifiedImagePreimage
import Langlands.GroupScheme.IntegralModel.SpecialFibreKernelDescent
import Langlands.GroupScheme.Lie.SchematicImage
import Langlands.GroupScheme.Rational.MinimalPseudoParabolicRangeReduction
import Langlands.GroupScheme.Rational.ParabolicAmbientTransport
import Langlands.GroupScheme.SubgroupFunctor.FpqcDescent

/-! # The reductive quotient Lie algebra of the depth-zero Moy–Prasad model -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel Pointwise
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.GroupScheme.GaloisPointComparison
open Langlands.BruhatTits.IntegralModels

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 100000

namespace Langlands.Geometry.Building

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

local notation "O" => fixedFieldIntegers F
local notation "K" => inertiaFixedField F
local notation "κ" => IsLocalRing.ResidueField (fixedFieldIntegers F)

local instance : IsDiscreteValuationRing O := (fixedFieldIntegers_strictHenselian F).1
local instance : HenselianLocalRing O := (fixedFieldIntegers_strictHenselian F).2.1
local instance : IsAlgClosed κ := (fixedFieldResidueIsAlgClosure F).isAlgClosed

local instance : Algebra ↥𝒪[F] O :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

local instance : IsScalarTower ↥𝒪[F] O K :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

local instance : IsLocalHom (algebraMap ↥𝒪[F] O) :=
  Valuation.HasExtension.instIsLocalHomValuationInteger
    (vR := ValuativeRel.valuation F) (vS := fixedFieldValuation F)

local instance : IsAffineHom (baseChanged F K G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (baseMap F K))
  infer_instance

local instance {R L : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    [Field L] [Algebra R L] [IsFractionRing R L]
    {H : GroupScheme (Spec (CommRingCat.of L))} (M : IntegralModel R L H) :
    IsAffineHom M.specialFibre.X.hom := by
  change IsAffineHom (pullback.snd M.group.X.hom (IntegralModel.residueBaseMap R))
  infer_instance

omit [IsAffineHom G.X.hom] in
private theorem baseChangeUnramified_smooth {M : IntegralModel ↥𝒪[F] F G}
    (hM : M.IsSmooth) : M.baseChangeUnramified.IsSmooth :=
  M.isSmooth_baseChange O K hM

omit [IsAffineHom G.X.hom] in
private theorem baseChangeUnramified_geometricallyConnected {M : IntegralModel ↥𝒪[F] F G}
    (hM : M.HasGeometricallyConnectedFibres) :
    M.baseChangeUnramified.HasGeometricallyConnectedFibres := by
  let : GeometricallyConnected M.group.X.hom := hM
  change GeometricallyConnected (pullback.snd M.group.X.hom (Spec.algebraMap ↥𝒪[F] O))
  infer_instance

omit [IsAffineHom G.X.hom] in
private theorem map_sectionRange_integralPointMap
    {M N : IntegralModel O K (baseChanged F K G)} (φ : M.Hom N (𝟙 _)) :
    (rationalPoints.map φ.hom).range.map N.integralPointMap = M.integralPoints := by
  ext y
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, (φ.integralPointMap_identity z).symm⟩
  · rintro ⟨z, rfl⟩
    exact ⟨rationalPoints.map φ.hom z, ⟨z, rfl⟩, φ.integralPointMap_identity z⟩

omit [IsAffineHom G.X.hom] in
private theorem map_sectionRange_reduction
    {M N : IntegralModel O K (baseChanged F K G)} (φ : M.Hom N (𝟙 _))
    (hM : M.IsSmooth) (hN : N.IsSmooth)
    (hker : IsSmoothConnectedUnipotent (GroupScheme.kernel φ.specialFibreMap)) :
    (rationalPoints.map φ.hom).range.map N.reduction =
      SchematicImage.rationalImage φ.specialFibreMap := by
  let : Smooth M.group.X.hom := hM
  let : Smooth N.group.X.hom := hN
  let : Smooth M.specialFibre.X.hom := by
    change Smooth (pullback.snd M.group.X.hom (IntegralModel.residueBaseMap O))
    infer_instance
  let : Smooth N.specialFibre.X.hom := by
    change Smooth (pullback.snd N.group.X.hom (IntegralModel.residueBaseMap O))
    infer_instance
  ext y
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    rw [φ.reduction_naturality]
    exact SchematicImage.map_mem_rationalImage φ.specialFibreMap (M.reduction z)
  · intro hy
    obtain ⟨w, rfl⟩ := (SchematicImage.mem_rationalImage _ _).mp hy
    obtain ⟨a, ha⟩ := SchematicImage.rationalPoints_imageProjection_surjective_of_unipotent_kernel
      φ.specialFibreMap hker w
    obtain ⟨z, hz⟩ := M.reduction_surjective hM a
    refine ⟨rationalPoints.map φ.hom z, ⟨z, rfl⟩, ?_⟩
    rw [φ.reduction_naturality, hz, ← ha, ← rationalPoints.map_comp_apply,
      SchematicImage.projection_inclusion]

variable (P : ParahoricBuildingData G) (hG : MoyPrasadModelStatement.{u})
  (hP : P.SatisfiesApartmentAxioms) (h : P.MinimalCongruentCentralizerOrder) (x : P.Apartment)

local notation "model" => P.moyPrasadModel hG hP h x
local notation "lattice" => P.moyPrasadLie hG hP h x

private theorem maximalIdeal_smul_lattice_zero_le {s : ℝ≥0} (hs : s ≤ 1) :
    𝓂[F] • lattice 0 ≤ lattice s := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  let M := model 0
  let L := P.unramifiedApartmentLift.2
  have hM : M.IsSmooth := P.moyPrasadModel_isSmooth hG hP h x 0
  have hcong : (M.congruenceModel hπ ((1 : ℕ+) : ℕ)).IsSmooth :=
    (IntegralModel.dilatationStructure.2 𝒪[F] F G M π hπ hM 1).1
  have hpts : (M.congruenceModel hπ ((1 : ℕ+) : ℕ)).baseChangeUnramified.integralPoints =
      (model 1).baseChangeUnramified.integralPoints := by
    rw [M.baseChangeUnramified_congruenceModel_integralPoints hπ (1 : ℕ+)]
    have h1 : (((1 : ℕ+) : ℕ) : ℝ≥0) = 1 := Nat.cast_one
    rw [unramifiedMoyPrasadCongruence F _ L.buildingData L.centralizer_isTorus (L.e x) 0
      M.baseChangeUnramified (baseChangeUnramified_smooth hM)
      (P.moyPrasadModel_unramifiedIntegralPoints hG hP h x 0) 1, h1, zero_add]
    exact (P.moyPrasadModel_unramifiedIntegralPoints hG hP h x 1).symm
  have hl := IntegralModel.lieLattice_le_of_unramified hcong
    (hpts.le.trans (P.moyPrasadModel_unramifiedIntegralPoints_antitone hG hP h x hs))
  rw [IntegralModel.congruenceModelLieLattice _ _ G M π hπ, PNat.one_coe, pow_one] at hl
  exact hl

private theorem unramified_depthZeroMap_kernel (s : ℝ≥0)
    (φ : (model s).baseChangeUnramified.Hom (model 0).baseChangeUnramified (𝟙 _)) :
    IsSmoothConnectedUnipotent (GroupScheme.kernel φ.specialFibreMap) := by
  let L := P.unramifiedApartmentLift.2
  exact unramifiedMoyPrasadKernel F _ L.buildingData L.centralizer_isTorus (L.e x) 0 s
    zero_le _ _
    (baseChangeUnramified_smooth (P.moyPrasadModel_isSmooth hG hP h x 0))
    (baseChangeUnramified_smooth (P.moyPrasadModel_isSmooth hG hP h x s))
    (P.moyPrasadModel_unramifiedIntegralPoints hG hP h x 0)
    (P.moyPrasadModel_unramifiedIntegralPoints hG hP h x s) φ

private theorem exists_small_positive_model :
    ∃ s ∈ Set.Ioc (0 : ℝ≥0) 1, ∀ t : ℝ≥0, 0 < t → t ≤ s →
      (model t).baseChangeUnramified.integralPoints =
        (model s).baseChangeUnramified.integralPoints := by
  classical
  let M (t : ℝ≥0) := (model t).baseChangeUnramified
  have hM (t : ℝ≥0) : (M t).IsSmooth :=
    baseChangeUnramified_smooth (P.moyPrasadModel_isSmooth hG hP h x t)
  let : ∀ t, Smooth (M t).group.X.hom := hM
  let : ∀ t, Smooth (M t).specialFibre.X.hom := fun t => by
    change Smooth (pullback.snd (M t).group.X.hom (IntegralModel.residueBaseMap O))
    infer_instance
  let : ∀ t, ConnectedSpace (M t).specialFibre.X.left := fun t =>
    (M t).hasConnectedSpecialFibre_of_geometricallyConnected
      ((M t).hasGeometricallyConnectedSpecialFibre_of_geometricallyConnected
        (baseChangeUnramified_geometricallyConnected
          (P.moyPrasadModel_hasGeometricallyConnectedFibres hG hP h x t)))
  let : ∀ t, GeometricallyIntegral (M t).specialFibre.X.hom := fun t =>
    smoothConnectedAffineGeometry.1 κ (M t).specialFibre inferInstance inferInstance inferInstance
  let φ (t : ℝ≥0) : (M t).Hom (M 0) (𝟙 _) :=
    (P.moyPrasadModelHom hG hP h x (zero_le (a := t))).baseChangeUnramifiedId
  let S (t : ℝ≥0) := (rationalPoints.map (φ t).hom).range
  let f (t : ℝ≥0) := (φ t).specialFibreMap
  let i (t : ℝ≥0) := SchematicImage.inclusion (f t)
  let I (t : ℝ≥0) := SchematicImage.rationalImage (f t)
  have hS (t : ℝ≥0) : (S t).map (M 0).integralPointMap = (M t).integralPoints :=
    map_sectionRange_integralPointMap (φ t)
  have hred (t : ℝ≥0) : (S t).map (M 0).reduction = I t :=
    map_sectionRange_reduction (φ t) (hM t) (hM 0)
      (unramified_depthZeroMap_kernel P hG hP h x t (φ t))
  have hK : (M 0).congruenceKernel.map (M 0).integralPointMap = (M 1).integralPoints := by
    change (M 0).congruenceSubgroup = (M 1).integralPoints
    rw [← IntegralModel.congruenceSubgroupAt_one]
    let L := P.unramifiedApartmentLift.2
    have h1 : (((1 : ℕ+) : ℕ) : ℝ≥0) = 1 := Nat.cast_one
    rw [unramifiedMoyPrasadCongruence F _ L.buildingData L.centralizer_isTorus (L.e x) 0
      (M 0) (hM 0) (P.moyPrasadModel_unramifiedIntegralPoints hG hP h x 0) 1, h1, zero_add]
    exact (P.moyPrasadModel_unramifiedIntegralPoints hG hP h x 1).symm
  have hanti := P.moyPrasadModel_unramifiedIntegralPoints_antitone hG hP h x
  have hsection (t : ℝ≥0) (ht : t ≤ 1) : S t = (I t).comap (M 0).reduction := by
    rw [← hred]
    symm
    apply Subgroup.comap_map_eq_self
    apply (Subgroup.map_le_map_iff_of_injective (M 0).integralPointMap_injective).mp
    rw [← IntegralModel.congruenceKernel, hK, hS]
    exact hanti ht
  have hIanti : Antitone I := by
    intro t v htv
    rw [← hred v, ← hred t]
    apply Subgroup.map_mono
    apply (Subgroup.map_le_map_iff_of_injective (M 0).integralPointMap_injective).mp
    rw [hS, hS]
    exact hanti htv
  let : ∀ t, Smooth (SchematicImage.image (f t)).X.hom := fun t =>
    HomImage.smooth_image (f t)
  let height (t : ℝ≥0) := (BorelExistence.coordinateKernel (i t)).height
  have hfinite (t : ℝ≥0) : height t ≠ ⊤ :=
    BorelExistence.coordinateKernel_height_ne_top (i t)
  have hex : ∃ n : ℕ, ∃ t ∈ Set.Ioc (0 : ℝ≥0) 1, (height t).toNat = n :=
    ⟨_, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩
  obtain ⟨s, hs, hmin⟩ := Nat.find_spec hex
  refine ⟨s, hs, fun t ht hts => ?_⟩
  have hheight : height s ≤ height t := by
    rw [← ENat.natCast_toNat (hfinite s), ← ENat.natCast_toNat (hfinite t)]
    exact_mod_cast hmin.trans_le (Nat.find_min' hex ⟨t, ⟨ht, hts.trans hs.2⟩, rfl⟩)
  have hle : I s ≤ I t := hIanti hts
  let : IsReduced (SchematicImage.image (f s)).X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field κ _
      (SchematicImage.image (f s)).X.hom
  obtain ⟨a, ha⟩ := SubgroupFunctor.exists_factor_of_algClosed_points (i := i s)
    (j := i t) (HomImage.isClosedSubgroup_inclusion (f t))
    (by
      change (rationalPoints.map (i s)).range ≤ (rationalPoints.map (i t)).range
      simpa only [I, SchematicImage.rationalImage_def] using hle)
  let : IsIso a := BorelExistence.isIso_of_coordinateKernel_height_le (i s) (i t) a
    (HomImage.isClosedSubgroup_inclusion (f s)) (HomImage.isClosedSubgroup_inclusion (f t))
    ha hheight
  have heq : I t = I s := by
    apply le_antisymm _ hle
    intro y hy
    obtain ⟨w, rfl⟩ := (SchematicImage.mem_rationalImage _ _).mp hy
    refine (SchematicImage.mem_rationalImage _ _).mpr ⟨rationalPoints.map (inv a) w, ?_⟩
    change rationalPoints.map (i s) (rationalPoints.map (inv a) w) = rationalPoints.map (i t) w
    rw [← rationalPoints.map_comp_apply, ← ha, IsIso.inv_hom_id_assoc]
  change (M t).integralPoints = (M s).integralPoints
  rw [← hS t, ← hS s, hsection t (hts.trans hs.2), hsection s hs.2, heq]

private theorem positive_depth_represents_plus (s : ℝ≥0) (hs : 0 < s)
    (hconst : ∀ t : ℝ≥0, 0 < t → t ≤ s →
      (model t).baseChangeUnramified.integralPoints =
        (model s).baseChangeUnramified.integralPoints) :
    P.moyPrasadLiePlus hG hP h x 0 = lattice s ∧
      (let L := P.unramifiedApartmentLift.2
       L.buildingData.minimalCongruentMoyPrasadPlus L.centralizer_isTorus (L.e x) 0) =
        (model s).baseChangeUnramified.integralPoints := by
  constructor
  · apply le_antisymm _ (P.moyPrasadLie_le_moyPrasadLiePlus hG hP h x hs)
    refine iSup₂_le fun t ht => ?_
    rcases le_total t s with hts | hst
    · exact (IntegralModel.lieLattice_eq_of_unramified
        (P.moyPrasadModel_isSmooth hG hP h x t) (P.moyPrasadModel_isSmooth hG hP h x s)
        (hconst t ht hts)).le
    · exact P.moyPrasadLie_antitone hG hP h x hst
  · rw [P.moyPrasadModel_unramifiedIntegralPoints]
    apply le_antisymm _ (le_iSup₂_of_le s hs le_rfl)
    refine iSup₂_le fun t ht => ?_
    have hle : (model t).baseChangeUnramified.integralPoints ≤
        (model s).baseChangeUnramified.integralPoints :=
      (le_total t s).elim (fun hts => (hconst t ht hts).le)
        (fun hst => P.moyPrasadModel_unramifiedIntegralPoints_antitone hG hP h x hst)
    simpa only [P.moyPrasadModel_unramifiedIntegralPoints] using hle

private theorem range_eq_of_transport
    {S S' : Scheme.{u}} (b : S' ⟶ S) [QuasiCompact b] [Flat b] [Surjective b]
    {H J A : GroupScheme S} {H' A' : GroupScheme S'}
    (q : H ⟶ A) (i : J ⟶ A) [Mono q.hom.hom] [Mono i.hom.hom]
    (e : (GroupScheme.baseChange b).obj A ≅ A')
    (d : (GroupScheme.baseChange b).obj H ≅ H') (j : H' ⟶ A')
    (hcomp : d.hom ≫ j = (GroupScheme.baseChange b).map q ≫ e.hom)
    (hrange : SubgroupFunctor.range j =
      SubgroupFunctor.range ((GroupScheme.baseChange b).map i ≫ e.hom)) :
    SubgroupFunctor.range q = SubgroupFunctor.range i := by
  have hTransport : SubgroupFunctor.range ((GroupScheme.baseChange b).map q ≫ e.hom) =
      SubgroupFunctor.range ((GroupScheme.baseChange b).map i ≫ e.hom) :=
    (congrArg (fun f => SubgroupFunctor.range f) hcomp.symm).trans
      ((SubgroupFunctor.range_iso_comp d j).trans hrange)
  have hBase := (SubgroupFunctor.range_comp_iso_eq_iff ((GroupScheme.baseChange b).map q)
    ((GroupScheme.baseChange b).map i) e).mp hTransport
  rw [SubgroupFunctor.range_baseChangeHom, SubgroupFunctor.range_baseChangeHom] at hBase
  exact SubgroupFunctor.range_eq_of_baseChange_eq b q i hBase

private theorem unramifiedResidue_isSeparable : Algebra.IsSeparable 𝓀[F] κ := by
  let A : Algebra 𝓀[F] κ := inferInstance
  have hA : A = (residueToFixedField F).toAlgebra := by
    apply Algebra.algebra_ext
    intro a
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective (R := ↥𝒪[F]) a
    rfl
  change @Algebra.IsSeparable 𝓀[F] κ _ _ A
  rw [hA]
  exact unramifiedQuotientResidue_isSeparable (F := F)

omit [IsAffineHom G.X.hom] in
private theorem rationalImage_eq_of_reduction_preimage
    {M N : IntegralModel O K (baseChanged F K G)} (ψ : M.Hom N (𝟙 _))
    (hM : M.IsSmooth) (hN : N.IsSmooth)
    (hker : IsSmoothConnectedUnipotent (GroupScheme.kernel ψ.specialFibreMap))
    (I : Subgroup (rationalPoints N.specialFibre))
    (hpts : (I.comap N.reduction).map N.integralPointMap = M.integralPoints) :
    SchematicImage.rationalImage ψ.specialFibreMap = I := by
  have hpre := Subgroup.map_injective N.integralPointMap_injective
    ((map_sectionRange_integralPointMap ψ).trans hpts.symm)
  calc
    SchematicImage.rationalImage ψ.specialFibreMap =
        (rationalPoints.map ψ.hom).range.map N.reduction :=
      (map_sectionRange_reduction ψ hM hN hker).symm
    _ = (I.comap N.reduction).map N.reduction :=
      congrArg (fun S => S.map N.reduction) hpre
    _ = I := Subgroup.map_comap_eq_self_of_surjective (N.reduction_surjective hN) I

private theorem range_eq_of_smooth_rational_ranges
    {k : Type u} [Field k] [IsAlgClosed k]
    {H J A : GroupScheme (Spec (CommRingCat.of k))}
    [Smooth H.X.hom] [Smooth J.X.hom] (j : H ⟶ A) (i : J ⟶ A)
    (hj : IsClosedSubgroup j) (hi : IsClosedSubgroup i)
    (hpts : (rationalPoints.map j).range = (rationalPoints.map i).range) :
    SubgroupFunctor.range j = SubgroupFunctor.range i := by
  let : IsReduced H.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ H.X.hom
  let : IsReduced J.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ J.X.hom
  exact le_antisymm (SubgroupFunctor.range_le_of_algClosed_points hi hpts.le)
    (SubgroupFunctor.range_le_of_algClosed_points hj hpts.ge)

omit [IsAffineHom G.X.hom] in
private theorem specialFibre_image_range_eq_of_unramified
    {M N : IntegralModel ↥𝒪[F] F G} (φ : M.Hom N (𝟙 G))
    {U : GroupScheme (Spec (CommRingCat.of 𝓀[F]))} (i : U ⟶ N.specialFibre)
    (hi : IsClosedSubgroup i)
    (hrange : SubgroupFunctor.range (SchematicImage.inclusion
        φ.baseChangeUnramifiedId.specialFibreMap) =
      SubgroupFunctor.range ((GroupScheme.baseChange (Spec.algebraMap 𝓀[F] κ)).map i ≫
        (N.specialFibreBaseChangeIso O K).hom)) :
    SubgroupFunctor.range (SchematicImage.inclusion φ.specialFibreMap) =
      SubgroupFunctor.range i := by
  let b := Spec.algebraMap 𝓀[F] κ
  let q := SchematicImage.inclusion φ.specialFibreMap
  let e := N.specialFibreBaseChangeIso O K
  let j := SchematicImage.inclusion φ.baseChangeUnramifiedId.specialFibreMap
  let d := φ.specialFibreImageBaseChangeIso O K
  have hcomp : d.hom ≫ j = (GroupScheme.baseChange b).map q ≫ e.hom :=
    φ.specialFibreImageBaseChangeIso_hom_comp O K
  obtain ⟨hsurj, hflat, hqc⟩ := fieldExtension_fpqc 𝓀[F] κ
  let : Surjective b := hsurj
  let : Flat b := hflat
  let : QuasiCompact b := hqc
  let : IsClosedImmersion q.hom.hom.left := HomImage.isClosedSubgroup_inclusion φ.specialFibreMap
  let : IsClosedImmersion i.hom.hom.left := hi
  let : Mono q.hom.hom := Over.mono_of_mono_left _
  let : Mono i.hom.hom := Over.mono_of_mono_left _
  exact range_eq_of_transport b q i e d j hcomp hrange

omit [IsAffineHom G.X.hom] in
private theorem unramified_isUnipotentRadical
    {D : RelativeComponentModelData ↥𝒪[F] F G}
    (Q : SpecialFibreQuotientData D) (hQ : Q.IsReductiveQuotient) :
    IsUnipotentRadical ((GroupScheme.baseChange (Spec.algebraMap 𝓀[F] κ)).map
      Q.radicalInclusion ≫ (D.neutral.specialFibreBaseChangeIso O K).hom) := by
  let : Algebra.IsSeparable 𝓀[F] κ := unramifiedResidue_isSeparable
  let : Smooth D.neutral.group.X.hom := D.neutral_smooth
  let : Smooth D.neutral.specialFibre.X.hom := by
    change Smooth (pullback.snd D.neutral.group.X.hom (IntegralModel.residueBaseMap ↥𝒪[F]))
    infer_instance
  let : ConnectedSpace D.neutral.specialFibre.X.left :=
    D.neutral.hasConnectedSpecialFibre_of_hasConnectedFibres D.neutral_connectedFibres
  exact (SeparableUnipotentRadical.isUnipotentRadical_baseChange hQ.1).comp_iso
    (D.neutral.specialFibreBaseChangeIso O K)

omit [IsAffineHom G.X.hom] in
private theorem range_eq_of_rationalPoints_radical
    {M N : IntegralModel O K (baseChanged F K G)} (ψ : M.Hom N (𝟙 _))
    (hM : M.IsSmooth) (hN : N.IsSmooth)
    {U : GroupScheme (Spec (CommRingCat.of κ))} (i : U ⟶ N.specialFibre)
    (hi : IsUnipotentRadical i)
    (hpts : SchematicImage.rationalImage ψ.specialFibreMap = (rationalPoints.map i).range) :
    SubgroupFunctor.range (SchematicImage.inclusion ψ.specialFibreMap) =
      SubgroupFunctor.range i := by
  let : Smooth M.group.X.hom := hM
  let : Smooth N.group.X.hom := hN
  let : Smooth M.specialFibre.X.hom := by
    change Smooth (pullback.snd M.group.X.hom (IntegralModel.residueBaseMap O))
    infer_instance
  let : Smooth N.specialFibre.X.hom := by
    change Smooth (pullback.snd N.group.X.hom (IntegralModel.residueBaseMap O))
    infer_instance
  let : GeometricallyReduced M.specialFibre.X.hom :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.geometricallyReduced_of_smooth _
  let : Smooth (SchematicImage.image ψ.specialFibreMap).X.hom :=
    HomImage.smooth_image ψ.specialFibreMap
  let : Smooth U.X.hom := hi.smooth
  exact range_eq_of_smooth_rational_ranges (SchematicImage.inclusion ψ.specialFibreMap) i
    (HomImage.isClosedSubgroup_inclusion ψ.specialFibreMap) hi.isClosedSubgroup
    (by simpa only [SchematicImage.rationalImage_def] using hpts)

private theorem range_depthZeroMap_eq_radical
    {D : RelativeComponentModelData ↥𝒪[F] F G} (hD : D.neutral = model 0)
    (Q : SpecialFibreQuotientData D) (hQ : Q.IsReductiveQuotient)
    (s : ℝ≥0) (φ : (model s).Hom D.neutral (𝟙 G))
    (hplus : (let L := P.unramifiedApartmentLift.2
        L.buildingData.minimalCongruentMoyPrasadPlus L.centralizer_isTorus (L.e x) 0) =
      (model s).baseChangeUnramified.integralPoints)
    (hker : IsSmoothConnectedUnipotent (GroupScheme.kernel
      φ.baseChangeUnramifiedId.specialFibreMap)) :
    SubgroupFunctor.range (SchematicImage.inclusion φ.specialFibreMap) =
      SubgroupFunctor.range Q.radicalInclusion := by
  let T := D.neutral.baseChangeUnramified
  let L := P.unramifiedApartmentLift.2
  let ψ := φ.baseChangeUnramifiedId
  let b := Spec.algebraMap 𝓀[F] κ
  let i := (GroupScheme.baseChange b).map Q.radicalInclusion ≫
    (D.neutral.specialFibreBaseChangeIso O K).hom
  have hi : IsUnipotentRadical i := unramified_isUnipotentRadical Q hQ
  have hT : T.IsSmooth := baseChangeUnramified_smooth D.neutral_smooth
  have hM := baseChangeUnramified_smooth (P.moyPrasadModel_isSmooth hG hP h x s)
  have hTpoints : T.integralPoints =
      L.buildingData.minimalCongruentMoyPrasad L.centralizer_isTorus (L.e x) 0 := by
    dsimp only [T]
    rw [hD]
    exact P.moyPrasadModel_unramifiedIntegralPoints hG hP h x 0
  have hpre := (unramifiedMoyPrasadRadicalPreimage F _ L.buildingData L.centralizer_isTorus
    (L.e x) 0 T hT hTpoints _ i hi).1 rfl
  have hpts := rationalImage_eq_of_reduction_preimage ψ hM hT hker (rationalPoints.map i).range
    (hpre.trans hplus)
  exact specialFibre_image_range_eq_of_unramified φ Q.radicalInclusion hQ.1.isClosedSubgroup
    (range_eq_of_rationalPoints_radical ψ hM hT i hi hpts)

/-- KP 13.3.2 for the Lie lattices of the selected Moy–Prasad models. -/
theorem moyPrasadReductiveQuotientLie : MoyPrasadReductiveQuotientLieStatement.{u} := by
  intro F _ _ _ _ G _ P hG hP h x D hD Q hQ
  obtain ⟨s, hs, hconst⟩ := exists_small_positive_model P hG hP h x
  obtain ⟨hLie, hPts⟩ := positive_depth_represents_plus P hG hP h x s hs.1 hconst
  let N := P.moyPrasadModel hG hP h x s
  let φ : N.Hom D.neutral (𝟙 G) :=
    hD.symm ▸ P.moyPrasadModelHom hG hP h x (zero_le (a := s))
  have hkerK : ∀ ψ : N.baseChangeUnramified.Hom D.neutral.baseChangeUnramified (𝟙 _),
      IsSmoothConnectedUnipotent (GroupScheme.kernel ψ.specialFibreMap) := by
    rw [hD]
    exact unramified_depthZeroMap_kernel P hG hP h x s
  have hker := φ.isSmoothConnectedUnipotent_kernel_of_baseChangeUnramified hkerK
  have hrange := range_depthZeroMap_eq_radical P hG hP h x hD Q hQ s φ hPts
    (hkerK φ.baseChangeUnramifiedId)
  have hN : N.IsSmooth := P.moyPrasadModel_isSmooth hG hP h x s
  let : Smooth N.group.X.hom := hN
  let : Smooth N.specialFibre.X.hom := by
    change Smooth (pullback.snd N.group.X.hom (IntegralModel.residueBaseMap ↥𝒪[F]))
    infer_instance
  let : ConnectedSpace N.specialFibre.X.left :=
    N.hasConnectedSpecialFibre_of_geometricallyConnected
      (N.hasGeometricallyConnectedSpecialFibre_of_geometricallyConnected
        (P.moyPrasadModel_hasGeometricallyConnectedFibres hG hP h x s))
  let : Smooth D.neutral.group.X.hom := D.neutral_smooth
  let : Smooth D.neutral.specialFibre.X.hom := by
    change Smooth (pullback.snd D.neutral.group.X.hom (IntegralModel.residueBaseMap ↥𝒪[F]))
    infer_instance
  let e := (HomImage.isClosedSubgroup_inclusion φ.specialFibreMap).sourceIsoOfRangeEq
    hQ.1.isClosedSubgroup hrange
  let p := SchematicImage.projection φ.specialFibreMap
  let sφ := p ≫ e.hom
  have hφ : φ.specialFibreMap = sφ ≫ Q.radicalInclusion := by
    dsimp only [sφ]
    rw [Category.assoc, IsClosedSubgroup.sourceIsoOfRangeEq_hom_comp]
    exact (SchematicImage.projection_inclusion φ.specialFibreMap).symm
  let : Smooth p.hom.hom.left := SchematicImage.smooth_projection_of_smooth_kernel
    φ.specialFibreMap hker.1
  let : IsIso e.hom.hom.hom.left := ((Grp.forget _) ⋙ Over.forget _).map_isIso e.hom
  have hsm : Smooth sφ.hom.hom.left := by
    change Smooth (p.hom.hom.left ≫ e.hom.hom.hom.left)
    infer_instance
  have hm : 𝓂[F] • D.neutral.lieLattice ≤ N.lieLattice := by
    rw [hD]
    exact maximalIdeal_smul_lattice_zero_le P hG hP h x hs.2
  have heq : Q.positiveLieLattice = P.moyPrasadLiePlus hG hP h x 0 := by
    rw [hLie]
    exact Q.positiveLieLattice_eq hQ φ sφ hφ hN hsm hm
  rw [← heq]
  refine ⟨Q.reductiveQuotientLieEquiv hQ, fun X => ?_⟩
  simp only [SpecialFibreQuotientData.reductiveQuotientLieEquiv, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk, LinearMap.quotKerEquivOfSurjective_apply_mk]

end Langlands.Geometry.Building
