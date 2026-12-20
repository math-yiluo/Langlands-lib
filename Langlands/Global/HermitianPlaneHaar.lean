import Langlands.Global.HermitianPlaneDual
import Langlands.Global.HermitianFrameIsometry
import Mathlib.MeasureTheory.Group.GeometryOfNumbers

/-! # Additive volume and compact intersections for adelic Hermitian isometries -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 140000
variable {ι D : Type} [Fintype ι] [Ring D] [Algebra ℚ D] [Module.Finite ℚ D]
    {d : ℕ} (e : Basis (Fin d) ℚ ((ι → D) × D × D))
local notation "A" => ℝ ⊗[ℚ] D
local notation "Af" => FiniteAdeles ℚ
local notation "F" => Af ⊗[ℚ] D
local notation "Z" => adelicPlaneSpace ι D
open Set
open scoped Classical ENNReal Pointwise
local notation "X" => planeSpaceOver ι D ℝ
local notation "Xf" => planeSpaceOver ι D Af
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : TopologicalSpace F := moduleTopology Af F
private local instance : IsModuleTopology Af F := ⟨rfl⟩
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : T2Space F := (planeCoefficientCoordinates (D := D) Af).symm.t2Space
private local instance : SecondCountableTopology F :=
  (planeCoefficientCoordinates (D := D) Af).secondCountableTopology
private local instance : IsTopologicalRing F := IsModuleTopology.isTopologicalRing Af F
private local instance : CompactSpace (AdeleQuotient ℚ) := compactSpace_adeleQuotient ℚ
private local instance : MeasurableSpace (RowVector ℚ d) := borel _
private local instance : BorelSpace (RowVector ℚ d) := ⟨rfl⟩

private local instance : LocallyCompactSpace F :=
  (planeCoefficientCoordinates (D := D) Af).isClosedEmbedding.locallyCompactSpace

/-- Real coordinates used by the row Schwartz space. -/
def archPlaneRow : X ≃L[ℝ] ArchRow ℚ d :=
  ((planeBasisOver e ℝ).equivFun.trans
    (LinearEquiv.piCongrRight fun _ : Fin d => realMixedEquiv)).toContinuousLinearEquiv

/-- The finite tuple of coordinates of a plane vector. -/
def finitePlaneRow : Xf ≃ₜ FinRow ℚ d :=
  let e := (planeBasisOver e Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

theorem planeRow_arch (x : Z) :
    archimedeanCoordinates ℚ d (planeRow e x) = archPlaneRow e x.1 := rfl

theorem planeRow_finite (x : Z) :
    finiteCoordinates ℚ d (planeRow e x) = finitePlaneRow e x.2 := rfl

private theorem plane_clopen_locallyConstant {Y : Type} [TopologicalSpace Y] {s : Set Y}
    (hs : IsClopen s) : IsLocallyConstant (s.indicator fun _ => (1 : ℂ)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : x ∈ s
  · filter_upwards [hs.2.mem_nhds hx] with y hy
    rw [indicator_of_mem hy, indicator_of_mem hx]
  · filter_upwards [hs.1.isOpen_compl.mem_nhds hx] with y hy
    rw [indicator_of_notMem hy, indicator_of_notMem hx]

/-- A real Schwartz function cut off on a finite compact open set. -/
def compactOpenPlaneTest (K : Set Xf) (φ : SchwartzMap X ℂ) : Z → ℂ :=
  (Prod.snd ⁻¹' K).indicator (φ ∘ Prod.fst)

theorem isPureSchwartzBruhat_compactOpenPlaneTest (K : Set Xf) (hk : IsCompact K) (hu : IsOpen K)
    (φ : SchwartzMap X ℂ) : IsPureSchwartzBruhat ℚ d (planeRowTest e (compactOpenPlaneTest K φ)) := by
  let S := finitePlaneRow e '' K
  have hK : IsCompact S := hk.image (finitePlaneRow e).continuous
  have ho : IsOpen S := (finitePlaneRow e).isOpenMap _ hu
  refine ⟨SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (archPlaneRow e).symm φ,
    S.indicator (fun _ => 1), plane_clopen_locallyConstant ⟨hK.isClosed, ho⟩,
    HasCompactSupport.of_support_subset_isCompact hK support_indicator_subset, ?_⟩
  funext X₀
  obtain ⟨x, rfl⟩ := (planeRow e).surjective X₀
  rw [planeRowTest, Function.comp_apply, ContinuousAddEquiv.symm_apply_apply, planeRow_arch,
    planeRow_finite, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  have hS : finitePlaneRow e x.2 ∈ S ↔ x.2 ∈ K :=
    (finitePlaneRow e).injective.mem_set_image
  by_cases hx : x.2 ∈ K <;> simp [compactOpenPlaneTest, indicator, hS, hx]

include e in
/-- A pure test whose real and finite factors are nonzero at the origin. -/
theorem exists_compactOpenPlaneTest_one :
    ∃ (K : Set Xf) (φ : SchwartzMap X ℂ), IsCompact K ∧ IsOpen K ∧ compactOpenPlaneTest K φ 0 = 1 := by
  let S := univ.pi (fun _ : Fin d => (integralFiniteAdeles ℚ : Set Af))
  have hk : IsCompact S := isCompact_univ_pi fun _ => isCompact_integralFiniteAdeles ℚ
  have ho : IsOpen S := isOpen_set_pi finite_univ fun _ _ => isOpen_integralFiniteAdeles ℚ
  let K := (finitePlaneRow e) ⁻¹' S
  have hmem : (0 : Xf) ∈ K := by
    change (planeCoordinatesOver e Af) (0 : Xf) ∈ S
    rw [map_zero]
    exact fun _ _ => (integralFiniteAdeles ℚ).zero_mem
  obtain ⟨g, -, hg, hs, -, h0⟩ :=
    exists_contDiff_tsupport_subset (E := X) (s := Set.univ) (x := 0) (n := ⊤) Filter.univ_mem
  have hg' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg.comp_left rfl
  let φ : SchwartzMap X ℂ := hg'.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hs)
  have hφ : φ 0 = 1 := by
    change (g 0 : ℂ) = 1
    rw [h0, Complex.ofReal_one]
  refine ⟨K,φ,(finitePlaneRow e).isCompact_preimage.mpr hk,ho.preimage (finitePlaneRow e).continuous,?_⟩
  rw [compactOpenPlaneTest,indicator_of_mem (show (0:Z) ∈ Prod.snd ⁻¹' K from hmem)]
  exact hφ

variable (θ : AlgebraInvolution ℚ D) (c : ι → D)
local notation "G" => adelicPlaneIsometries θ c
local notation "T" => adelicPlaneAction θ c
local notation "P" => adelicPlanePairing θ c

theorem compactOpenPlaneTest_action (K : Set Xf) (hk : IsCompact K) (ho : IsOpen K)
    (φ : SchwartzMap X ℂ) (g : G) :
    planeRowTest e (compactOpenPlaneTest K φ ∘ T g) ∈ schwartzBruhat ℚ d := by
  let U := g.1.val.symm.toContinuousLinearEquiv
  let V : Xf ≃ₜ Xf := ⟨g.2.val.symm.toEquiv,
    IsModuleTopology.continuous_of_linearMap g.2.val.symm.toLinearMap,
    IsModuleTopology.continuous_of_linearMap g.2.val.toLinearMap⟩
  let ψ := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U φ
  have he : compactOpenPlaneTest K φ ∘ T g = compactOpenPlaneTest (V ⁻¹' K) ψ := by
    funext x
    simp only [Function.comp_apply,compactOpenPlaneTest,indicator,mem_preimage,ψ,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
    rfl
  rw [he]
  exact Submodule.subset_span (isPureSchwartzBruhat_compactOpenPlaneTest e _
    (V.isCompact_preimage.mpr hk) (ho.preimage V.continuous) ψ)

variable [IsSimpleRing D] (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i))

include hc hu in
theorem integral_planeFourier_of_schwartzBruhat (f : Z → ℂ)
    (hf : planeRowTest e f ∈ schwartzBruhat ℚ d) :
    (∫ x, phaseFourier (planeHaar e) P f x ∂planeHaar e) = f 0 := by
  obtain ⟨hi,hs⟩ := planeFourier_properties e θ c hc hu f hf
  exact integral_planeFourier e θ c hc hu f (isPlaneRowTest_of_schwartzBruhat e f hf) hi hs

include hc hu in
theorem measurePreserving_adelicPlaneAction (g : G) :
    MeasurePreserving (T g) (planeHaar e) (planeHaar e) := by
  obtain ⟨K,φ,hk,ho,h0⟩ := exists_compactOpenPlaneTest_one e
  refine measurePreserving_of_phaseInversion (planeHaar e) P (T g)
    (adelicPlanePairing_isometry θ c g) (compactOpenPlaneTest K φ) (h0.trans_ne one_ne_zero) ?_ ?_
  · exact integral_planeFourier_of_schwartzBruhat e θ c hc hu _
      (Submodule.subset_span (isPureSchwartzBruhat_compactOpenPlaneTest e K hk ho φ))
  · intro _ _
    exact integral_planeFourier_of_schwartzBruhat e θ c hc hu _
      (compactOpenPlaneTest_action e θ c K hk ho φ g)

local notation "Λ" => planeVectorLattice ι D
include e hc hu in
theorem exists_compact_plane_hits :
    ∃ C : Set Z, IsCompact C ∧ ∀ g : G, ∃ γ : Λ, γ ≠ 0 ∧ T g γ ∈ C := by
  have htop : 1 < planeHaar e univ := by
    rw [measure_univ_of_isAddLeftInvariant]
    exact ENNReal.one_lt_top
  have : SigmaCompactSpace Z := by infer_instance
  have : IsFiniteMeasureOnCompacts (planeHaar e) := by infer_instance
  have : MeasurableAdd Z := ⟨fun _ => (continuous_const.add continuous_id).measurable,
    fun _ => (continuous_id.add continuous_const).measurable⟩
  have : Regular (planeHaar e) := by
    let K : TopologicalSpace.PositiveCompacts Z := Classical.arbitrary _
    exact regular_of_isAddLeftInvariant K.isCompact K.interior_nonempty K.isCompact.measure_lt_top.ne
  obtain ⟨C,_,hC,hvol⟩ := isOpen_univ.exists_lt_isCompact htop
  refine ⟨_,(hC.prod hC).image (continuous_fst.sub continuous_snd),?_⟩
  intro g
  have hm := measurePreserving_adelicPlaneAction e θ c hc hu g
  have hlt : planeHaar e (planeDomain e) < planeHaar e (T g ⁻¹' C) := by
    rw [planeHaar_planeDomain,hm.measure_preimage hC.measurableSet.nullMeasurableSet]
    exact hvol
  obtain ⟨x,y,hxy,hnd⟩ := exists_pair_mem_lattice_not_disjoint_vadd
    (isAddFundamentalDomain_planeDomain e) (hm.measurable hC.measurableSet).nullMeasurableSet hlt
  obtain ⟨_,⟨v,hv,rfl⟩,w,hw,hvw⟩ := Set.not_disjoint_iff.mp hnd
  refine ⟨x-y,sub_ne_zero.mpr hxy,?_⟩
  simp_rw [AddSubgroup.vadd_def, vadd_eq_add, add_comm _ w, ← sub_eq_sub_iff_add_eq_add,
    ← AddSubgroup.coe_sub] at hvw
  rw [← hvw]
  refine ⟨(T g w,T g v),⟨hw,hv⟩,?_⟩
  exact (map_sub (T g) w v).symm

end Langlands.Global.WeilSiegel
