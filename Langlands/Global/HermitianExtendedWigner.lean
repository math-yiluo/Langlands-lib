import Langlands.Global.HermitianPlaneTheta
import Langlands.Global.WignerOverlap

/-! # Wigner decay on an extended Hermitian space -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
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
private local instance : LocallyCompactSpace F :=
  (planeCoefficientCoordinates (D := D) Af).isClosedEmbedding.locallyCompactSpace
open Langlands.Automorphic.CuspidalWhittaker
open Filter Metric
private local instance : CompactSpace (AdeleQuotient ℚ) := compactSpace_adeleQuotient ℚ
private local instance : MeasurableSpace (RowVector ℚ d) := borel _
private local instance : BorelSpace (RowVector ℚ d) := ⟨rfl⟩
private local instance : ContinuousSMul Af F := IsModuleTopology.toContinuousSMul Af F
private local instance : BorelSpace Z := inferInstance
private local instance : SecondCountableTopology Z := inferInstance
private local instance : SigmaCompactSpace Z := inferInstance
private local instance : SigmaFinite (planeHaar e) := inferInstance
private local instance : MeasurableAdd₂ Z := ⟨continuous_add.measurable⟩
private local instance : MeasurableNeg Z := ⟨continuous_neg.measurable⟩
private local instance : (planeHaar e).Regular :=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
private local instance : (planeHaar e).IsNegInvariant := IsAddHaarMeasure.isNegInvariant_of_regular _

/-- Every compact finite set lies in a compact open additive subgroup. -/
theorem exists_compact_open_plane_subgroup {S : Set Xf} (hS : IsCompact S) :
    ∃ U : AddSubgroup Xf, IsCompact (U : Set Xf) ∧ IsOpen (U : Set Xf) ∧ S ⊆ U := by
  let D₀ := ⋃ i : ι, (fun x : Xf => x.1 i) '' S
  have hD : IsCompact D₀ := isCompact_iUnion fun i =>
    hS.image ((continuous_apply i).comp continuous_fst)
  obtain ⟨U,hU,ho,hs⟩ := exists_compact_open_frame_subgroup
    (hD.union ((hS.image continuous_snd.fst).union (hS.image continuous_snd.snd)))
  refine ⟨planeDisplacements U ι,isCompact_planeDisplacements U hU,?_,fun x hx =>
    ⟨fun i => hs (.inl (mem_iUnion.mpr ⟨i,x,hx,rfl⟩)),
    hs (.inr (.inl ⟨x,hx,rfl⟩)),hs (.inr (.inr ⟨x,hx,rfl⟩))⟩⟩
  have hp : IsOpen (univ.pi fun _ : ι => (U : Set F)) := isOpen_set_pi finite_univ fun _ _ => ho
  convert hp.prod (ho.prod ho) using 1
  ext x
  simp [planeDisplacements,Set.mem_pi]

/-- A common majorant for a family with uniform decay. -/
theorem HasTestDecay.planeBox {J : Type*} {f : J → Z → ℂ} (h : HasTestDecay f) :
    ∃ U : AddSubgroup Xf, IsCompact (U : Set Xf) ∧ IsOpen (U : Set Xf) ∧
      ∃ φ : SchwartzMap X ℂ, ∀ j x, ‖f j x‖ ≤ ‖compactOpenPlaneTest U φ x‖ := by
  obtain ⟨K,φ,hK,hs,hm⟩ := HasSplitDecay.majorant h
  obtain ⟨U,hU,ho,hl⟩ := exists_compact_open_plane_subgroup hK
  refine ⟨U,hU,ho,φ,fun j x => ?_⟩
  by_cases hx : f j x = 0
  · simp [hx]
  rw [compactOpenPlaneTest,indicator_of_mem (show x ∈ Prod.snd ⁻¹' (U : Set Xf) from hl (hs (j,x) hx))]
  exact hm (j,x)

theorem hasTestDecay_of_planeRow {f : Z → ℂ} (h : IsRowDominated ℚ d (planeRowTest e f)) :
    HasTestDecay (fun _ : Unit => f) := by
  obtain ⟨S,hS,hs⟩ := exists_plane_finite_support e f h
  refine ⟨⟨S,hS,fun j => hs j.2⟩,fun k => ?_⟩
  obtain ⟨C,_,hC⟩ := exists_plane_real_bound e f h k
  refine ⟨2 ^ k * C,fun j => ?_⟩
  have hle : 1 + ‖j.2.1‖ ≤ 2 * max 1 ‖j.2.1‖ := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle k) (norm_nonneg _)).trans ?_
  rw [mul_pow,mul_assoc,mul_comm _ ‖f j.2‖]
  exact mul_le_mul_of_nonneg_left (hC j.2) (by positivity)

theorem isPlaneRowTest_of_decay {f : Z → ℂ} (hc : Continuous f) (h : HasTestDecay (fun _ : Unit => f)) :
    IsPlaneRowTest e f := by
  obtain ⟨K,hK,ho,φ,hφ⟩ := h.planeBox
  obtain ⟨-,hi,a,hn,hs,hd⟩ := isPureSchwartzBruhat_properties ℚ d
    (isPureSchwartzBruhat_compactOpenPlaneTest e K hK ho φ)
  have h' (x) : ‖planeRowTest e f x‖ ≤ ‖planeRowTest e (compactOpenPlaneTest K φ) x‖ := hφ () _
  refine ⟨hc,(integrable_planeRowTest_iff e f).mp ?_,a,hn,?_,?_⟩
  · exact hi.mono (hc.comp (planeRow e).symm.continuous).aestronglyMeasurable (Eventually.of_forall h')
  · intro x hx
    exact hs x (norm_pos_iff.mp ((norm_pos_iff.mpr hx).trans_le (h' x)))
  · intro n
    obtain ⟨C,hC⟩ := hd n
    exact ⟨C,fun x => (mul_le_mul_of_nonneg_left (h' x) (by positivity)).trans (hC x)⟩

local notation "μ₀" => planeHaar e

theorem planeHaar_hasSplitMajorants : HasSplitMajorants μ₀ := by
  intro K hK φ
  obtain ⟨U,hU,ho,hl⟩ := exists_compact_open_plane_subgroup hK
  have ht := isPlaneRowTest_of_schwartzBruhat e _ (Submodule.subset_span
    (isPureSchwartzBruhat_compactOpenPlaneTest e U hU ho φ))
  refine ⟨_,ht.2.1.norm,fun z => ⟨norm_nonneg _,fun hz => ?_⟩⟩
  rw [compactOpenPlaneTest,indicator_of_mem (show z ∈ Prod.snd ⁻¹' (U : Set Xf) from hl hz)]
  exact le_rfl

variable (θ : AlgebraInvolution ℚ D) (c : ι → D)
local notation "P" => adelicPlanePairing θ c
local notation "T" => phaseFourier μ₀ P

omit [Module.Finite ℚ D] in
theorem adelicPlanePairing_swap (x y : Z) : P x y = P y x := by
  unfold adelicPlanePairing
  rw [planePolar_swap,planePolar_swap (θ.baseChange Af)]

theorem measurable_planePairing : Measurable fun p : Z × Z => (P p.1 p.2 : ℂ) :=
  (continuous_subtype_val.comp (continuous_adelicPlanePairing θ c)).measurable

private theorem continuous_transform {W : Type} [TopologicalSpace W] [FirstCountableTopology W]
    [MeasurableSpace W] [BorelSpace W] (μ : Measure W) (p : W → W → Circle)
    (hp : Continuous fun z : W × W => p z.1 z.2) {f : W → ℂ} (hi : Integrable f μ) :
    Continuous (phaseFourier μ p f) := by
  unfold phaseFourier
  refine continuous_of_dominated (bound := fun x => ‖f x‖) (fun y => ?_)
    (fun y => Eventually.of_forall fun x => by simp) hi.norm
    (Eventually.of_forall fun x => ?_)
  · have h : Continuous fun x => (p x y : ℂ) := continuous_subtype_val.comp
      (hp.comp (continuous_id.prodMk continuous_const))
    exact hi.aestronglyMeasurable.mul h.aestronglyMeasurable
  · have h : Continuous fun y => (p x y : ℂ) := continuous_subtype_val.comp
      (hp.comp (continuous_const.prodMk continuous_id))
    exact continuous_const.mul h

/-- An integrable continuous row test with joint decay of its Wigner transform. -/
def IsPlaneWignerTest (f : Z → ℂ) : Prop :=
  IsPlaneRowTest e f ∧ HasWignerDecay μ₀ P (fun _ : Unit => f)

private def planeHalf (x : Xf) : Xf := algebraMap ℚ Af (2 : ℚ)⁻¹ • x

omit [Fintype ι] [Module.Finite ℚ D] in
private theorem planeHalf_add (x : Xf) : planeHalf (x + x) = x := by
  rw [planeHalf, ← two_smul Af x, smul_smul, ← map_ofNat (algebraMap ℚ Af) 2,
    ← map_mul, inv_mul_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), map_one, one_smul]

variable {e θ c} {f : adelicPlaneSpace ι D → ℂ}

theorem IsPlaneWignerTest.transform (h : IsPlaneWignerTest e θ c f) : IsPlaneRowTest e (T f) := by
  refine isPlaneRowTest_of_decay e (continuous_transform μ₀ P (continuous_adelicPlanePairing θ c) h.1.2.1) ?_
  exact h.2.transform (planeHaar_hasSplitMajorants e) planeHalf
    (continuous_const_smul (algebraMap ℚ Af (2 : ℚ)⁻¹)) planeHalf_add
    (adelicPlanePairing_add_right θ c) (adelicPlanePairing_add_left θ c)
    (measurable_planePairing θ c) (fun _ => h.1.1.measurable) (fun _ => h.1.2.1)

variable [IsSimpleRing D] (hc : ∀ i, θ (c i) = c i) (hu : ∀ i, IsUnit (c i))
open scoped ComplexConjugate

include hc hu in
theorem IsPlaneWignerTest.inversion (h : IsPlaneWignerTest e θ c f) (x : Z) :
    (∫ y, T f y * conj (P x y : ℂ) ∂μ₀) = f x :=
  planeFourier_inversion e θ c hc hu f h.1 h.transform.2.1
    (summable_planeVectorLattice_add e _ h.transform.2.2) x

include hc hu in
theorem IsPlaneWignerTest.fourier (h : IsPlaneWignerTest e θ c f) : IsPlaneWignerTest e θ c (T f) := by
  have ht := h.transform
  refine ⟨ht,h.2.transport id _ (fun _ _ y => y) (fun _ x _ => -x) ?_ ?_ 1 le_rfl ?_⟩
  · intro _ x y
    rw [phaseWigner_fourier μ₀ P _ (adelicPlanePairing_add_right θ c) (adelicPlanePairing_swap θ c)
      (measurable_planePairing θ c) h.1.1.measurable h.1.2.1 ht.1.measurable ht.2.1
      (h.inversion hc hu), norm_mul, Circle.norm_coe, one_mul]
  · intro K hK
    refine ⟨(fun t : Xf × Xf => (-t.2,t.1)) '' K,hK.image (by fun_prop),fun _ x y hxy => ⟨_,hxy,?_⟩⟩
    simp
  · intro _ x y
    simp [Prod.norm_def,max_comm]

include hc hu in
theorem HasWignerDecay.plane_original {J : Type*} {g : J → Z → ℂ} (h : HasWignerDecay μ₀ P g)
    (hg : ∀ j, IsPlaneWignerTest e θ c (g j)) : HasTestDecay g := by
  exact h.original (planeHaar_hasSplitMajorants e) planeHalf
    (continuous_const_smul (algebraMap ℚ Af (2 : ℚ)⁻¹)) planeHalf_add
    (adelicPlanePairing_add_right θ c) (adelicPlanePairing_add_left θ c)
    (measurable_planePairing θ c) (fun j => (hg j).1.1.measurable) (fun j => (hg j).1.2.1)
    (adelicPlanePairing_swap θ c) (fun j => (hg j).transform.1.measurable)
    (fun j => (hg j).transform.2.1) (fun j => (hg j).inversion hc hu)

variable (e θ c)
include hc hu in
/-- The dual rational basis gives the needed bound on the Fourier transform. -/
theorem isPlaneWignerTest_of_schwartzBruhat (f : Z → ℂ) (hf : planeRowTest e f ∈ schwartzBruhat ℚ d) :
    IsPlaneWignerTest e θ c f := by
  have h := isPlaneRowTest_of_schwartzBruhat e f hf
  have ht := planeFourier_isPlaneRowTest e θ c hc hu f hf
  refine ⟨h,(hasTestDecay_of_planeRow e h.2.2).wigner (planeHaar_hasSplitMajorants e)
    (adelicPlanePairing_add_right θ c) (adelicPlanePairing_swap θ c) (measurable_planePairing θ c)
    (fun _ => h.1.measurable) (fun _ => h.2.1) (fun _ => ht.1.measurable)
    (fun _ => (planeFourier_properties e θ c hc hu f hf).1)
    (fun _ => planeFourier_inversion_of_schwartzBruhat e θ c hc hu f hf) ?_⟩
  exact hasTestDecay_of_planeRow (planeDualBasis e θ c hc hu) ht.2.2

end Langlands.Global.WeilSiegel
