import Langlands.Global.HermitianExtendedRectangle

/-! # Diagonal block scaling on Hermitian rectangles -/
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
open Filter _root_.Topology
variable {r : ℕ}
variable (θ : AlgebraInvolution ℚ D) (c : ι → D) (b : Basis (Fin r) ℚ (rationalLevels θ))
private local instance : BorelSpace Z := inferInstance
private local instance : SecondCountableTopology Z := inferInstance
private local instance : MeasurableSpace Af := borel _
private local instance : BorelSpace Af := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : TotallyDisconnectedSpace Af := finiteAdeles_totallyDisconnectedSpace ℚ
private local instance : TotallyDisconnectedSpace F :=
  (planeCoefficientCoordinates (D := D) Af).symm.totallyDisconnectedSpace
local notation "Y" => (Fin r → Af)
local notation "Wf" => (ι → F)
local notation "Q" => adelicPlanePhase θ c
local notation "μ₀" => planeHaar e

/-- The finite trace coordinates arising from the diagonal block. -/
def finiteBlockTuple (x : Wf) : Y := finitePlaneLevelTuple θ c b (x,0,0)

variable (hfix : ∀ i, θ (c i) = c i)

include hfix in
private theorem phase_compensation [IsSimpleRing D] (x₀ x : Wf) (y z : F)
    (hz : finitePlaneLinear θ b y z = finiteBlockTuple θ c b x - finiteBlockTuple θ c b x₀)
    (t : symmetricFrequency θ) :
    (Q t (0,(x,0,0)))⁻¹ = (Q t (0,(x₀,0,0)))⁻¹ * finiteHyperbolicPhase θ c t y z := by
  have he (v : Xf) : traceLevelLift θ b Af (finitePlaneLevelTuple θ c b v) = planeValueOver θ c Af v :=
    traceLevelLift_of_symmetric θ b Af (planeValueOver_fixed θ c hfix Af v)
  have hv : finitePlaneLevelTuple θ c b (x₀,y,z) = finitePlaneLevelTuple θ c b (x,0,0) := by
    rw [← sub_add_cancel (finitePlaneLevelTuple θ c b (x,0,0)) (finitePlaneLevelTuple θ c b (x₀,0,0)),
        ← show finitePlaneLinear θ b y z = finitePlaneLevelTuple θ c b (x,0,0) -
          finitePlaneLevelTuple θ c b (x₀,0,0) from hz]
    change traceLevelLinear θ b Af (planeValueOver θ c Af _) = _ +
      traceLevelLinear θ b Af (planeValueOver θ c Af _)
    simp only [planeValueOver,extendedFramePair,finitePlaneLinear_apply,map_zero,zero_mul,add_zero,map_add]
    abel
  have hv' : planeValueOver θ c Af (x,0,0) = planeValueOver θ c Af (x₀,y,z) := by
    rw [← he, ← he (x₀,y,z), hv]
  unfold planeValueOver at hv'
  unfold finiteHyperbolicPhase adelicPlanePhase planeTraceValue
  rw [hv']
  simp only [extendedFramePair,diagonalPair,Pi.zero_apply,Finset.sum_const_zero,Prod.fst_zero,
    Prod.snd_zero,map_zero,zero_mul,mul_zero,zero_add,add_zero]
  rw [← mul_inv, ← splitCharacter_add, add_zero, mul_add, map_add]

variable (δ : Measure (ι → FiniteAdeles ℚ ⊗[ℚ] D)) [δ.IsAddHaarMeasure]
    (μ : Measure (FiniteAdeles ℚ ⊗[ℚ] D)) [μ.IsAddHaarMeasure] (U : AddSubgroup (FiniteAdeles ℚ ⊗[ℚ] D))

private theorem character_period (hU : MeasurableSet (U : Set F)) (χ : F → Circle)
    (ha : ∀ x y, χ (x + y) = χ x * χ y) (x : F) (hx : x ∈ U) :
    (χ x : ℂ) * (∫ z in U, (χ z : ℂ) ∂μ) = ∫ z in U, (χ z : ℂ) ∂μ := by
  have he := integral_add_left_eq_self (μ := μ) ((U : Set F).indicator (fun z => (χ z : ℂ))) x
  have ht (z : F) : (U : Set F).indicator (fun w => (χ w : ℂ)) (x+z) =
      (χ x : ℂ) * (U : Set F).indicator (fun w => (χ w : ℂ)) z := by
    by_cases hz : z ∈ U
    · rw [indicator_of_mem (U.add_mem hx hz),indicator_of_mem hz,ha,Circle.coe_mul]
    · rw [indicator_of_notMem (mt (U.add_mem_cancel_left hx).mp hz),indicator_of_notMem hz,mul_zero]
  simp_rw [ht,integral_const_mul,integral_indicator hU] at he
  exact he

include μ

include hfix in
private theorem phase_scale [IsSimpleRing D] (hU : IsCompact (U : Set F)) {K : Set F} (hk : IsCompact K)
    (x₀ : Wf) (T : Set Wf)
    (h : ∀ x ∈ T, ∀ y ∈ K, finiteBlockTuple θ c b x - finiteBlockTuple θ c b x₀ ∈
      finitePlaneLinear θ b y '' (U : Set F)) (φ : SchwartzMap X ℂ) (t : symmetricFrequency θ) :
    ∃ C : ℂ, ∀ S ⊆ T, MeasurableSet S →
      planePhaseIntegral e θ c (extendedRectangleTest S K U φ) t = (δ.real S : ℂ) * C := by
  obtain ⟨C,hC⟩ := planePhaseIntegral_extendedRectangle e θ c δ μ U hU φ t
  let G := fun x : Wf => (((Q t (0,(x,0,0)))⁻¹ : Circle) : ℂ)
  let H := fun w : F × F => (finiteHyperbolicPhase θ c t w.1 w.2 : ℂ)
  let I := ∫ w in K ×ˢ (U : Set F), H w ∂μ.prod μ
  have hc : Continuous (fun w : F × F => finiteHyperbolicPhase θ c t w.1 w.2) :=
    ((continuous_adelicPlanePhase θ c t).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id'))).inv
  have hi : IntegrableOn H (K ×ˢ (U : Set F)) (μ.prod μ) :=
    (continuous_subtype_val.comp hc).continuousOn.integrableOn_compact (hk.prod hU)
  have he (x : Wf) (hx : x ∈ T) : G x * I = G x₀ * I := by
    unfold I
    rw [setIntegral_prod _ hi, ← integral_const_mul, ← integral_const_mul]
    apply setIntegral_congr_fun hk.measurableSet
    intro y hy
    obtain ⟨z,hz,he⟩ := h x hx y hy
    have hg : G x = G x₀ * H (y,z) := by
      unfold G H
      rw [phase_compensation θ c b hfix x₀ x y z he, Circle.coe_mul]
    dsimp only
    rw [hg,mul_assoc]
    exact congrArg (G x₀ * ·) (character_period μ U hU.measurableSet _
      (finiteHyperbolicPhase_add θ c t y) z hz)
  refine ⟨C * (G x₀ * I), fun S hs hm => ?_⟩
  rw [hC S K hm hk.measurableSet]
  change C * ((∫ x in S, G x ∂δ) * I) = _
  rw [← integral_mul_const, setIntegral_congr_fun hm (g := fun _ => G x₀ * I)
    (fun x hx => he x (hs hx)),setIntegral_const,Complex.real_smul,mul_left_comm]

set_option maxHeartbeats 850000 in
private theorem constant_scale (hU : IsCompact (U : Set F)) {K : Set F} (hk : IsCompact K)
    (φ : SchwartzMap X ℂ) : ∃ C : ℂ, ∀ S : Set Wf, MeasurableSet S →
      (∫ z, extendedRectangleTest S K U φ z ∂μ₀) = (δ.real S : ℂ) * C := by
  let dx : Measure X := addHaar
  let : dx.IsAddHaarMeasure := inferInstanceAs (addHaar (G := X)).IsAddHaarMeasure
  let ρ := dx.prod (δ.prod (μ.prod μ))
  let : (μ.prod μ).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (δ.prod (μ.prod μ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : ρ.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨k, hk'⟩ : ∃ k : NNReal, μ₀ = k • ρ := ⟨_, isAddLeftInvariant_eq_smul μ₀ ρ⟩
  refine ⟨((k : ℝ) : ℂ) * (∫ v, φ v ∂dx) * ∫ _ in K ×ˢ (U : Set F), (1 : ℂ) ∂μ.prod μ,
    fun S hs => ?_⟩
  have he : (∫ z, extendedRectangleTest S K U φ z ∂ρ) = (∫ v, φ v ∂dx) *
      ((∫ _ in S, (1 : ℂ) ∂δ) * ∫ _ in K ×ˢ (U : Set F), (1 : ℂ) ∂μ.prod μ) := by
    rw [← setIntegral_prod_mul, ← integral_indicator (hs.prod (hk.measurableSet.prod hU.measurableSet)),
      ← integral_prod_mul]
    apply integral_congr_ae
    refine ae_of_all _ ?_
    rintro ⟨v,x,y,z⟩
    by_cases h : (x,y,z) ∈ S ×ˢ K ×ˢ (U : Set F) <;>
      simp [extendedRectangleTest,compactOpenPlaneTest,h]
  rw [hk', integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul, he,
    setIntegral_const,Complex.real_smul]
  ring


variable [IsSimpleRing D] [Nonempty ι] (hu : ∀ i, IsUnit (c i))
    (hθ : θ.IsSecondKind) (hd : ∀ u : D, u ≠ 0 → IsUnit u)

include hfix hu hθ hd in
/-- If all differences from a fixed diagonal value can be compensated inside
the last subgroup at each middle point, the integral is proportional to the
Haar mass of the first factor on every compact open subset. -/
theorem IsPlaneKernelLimit.scale_extendedRectangle {ξ : Measure Z} {m : ℂ}
    (hl : IsPlaneKernelLimit e θ c b ξ m)
    (hc : IsCompact (U : Set F)) (ho : IsOpen (U : Set F))
    {K : Set F} (hk : IsCompact K) (hs : K ⊆ U)
    (x₀ : Wf) (T : Set Wf)
    (h : ∀ x ∈ T, ∀ y ∈ K, finiteBlockTuple θ c b x - finiteBlockTuple θ c b x₀ ∈
      finitePlaneLinear θ b y '' (U : Set F)) (φ : SchwartzMap X ℂ) (hφ : HasCompactSupport φ) :
    ∃ C : ℂ, ∀ S ⊆ T, IsCompact S → IsOpen S →
      (∫ z, extendedRectangleTest S K U φ z ∂ξ) = (δ.real S : ℂ) * C := by
  obtain ⟨C,hC⟩ := constant_scale e δ μ U hc hk φ
  choose C₁ hD using phase_scale e θ c b hfix δ μ U hc hk x₀ T h φ
  refine ⟨m * (C + ∑' t, C₁ t), fun S hS hsc hso => ?_⟩
  have he := IsPlaneKernelLimit.integral_extendedRectangle e θ c b hfix hu hθ hd hl hsc hso U hc ho hk hs φ hφ
  rw [he.2, phaseIntegralSeries, hC S hsc.measurableSet]
  have hd : (∑' t, planePhaseIntegral e θ c (extendedRectangleTest S K U φ) t) =
      (δ.real S : ℂ) * ∑' t, C₁ t := by
    rw [← tsum_mul_left]
    exact tsum_congr fun t => hD t S hS hsc.measurableSet
  change m * (_ + ∑' t, planePhaseIntegral e θ c (extendedRectangleTest S K U φ) t) = _
  rw [hd, ← mul_add, mul_left_comm]

end Langlands.Global.WeilSiegel
