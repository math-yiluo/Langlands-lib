import Langlands.Global.HermitianPlaneRectangle

/-! # Local Haar scaling in the first finite coordinate -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField Filter Topology Set
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
open Langlands.Automorphic.CuspidalWhittaker
variable {r d : ℕ}
variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (σ : AlgebraInvolution ℚ B)
    (a : rationalLevels σ) (c : Basis (Fin r) ℚ (rationalLevels σ))
    (b : Basis (Fin d) ℚ (B × B × B))
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "Z" => ((A × A × A) × (Bf × Bf × Bf))
local notation "μ₀" => frameHaar b
local notation "Q" => adelicFramePhase σ a
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : T2Space Af := Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ

private def finiteCoordinates : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : T2Space Bf := (finiteCoordinates (B := B)).symm.t2Space
private local instance : LocallyCompactSpace Bf :=
  (finiteCoordinates (B := B)).isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bf :=
  (finiteCoordinates (B := B)).secondCountableTopology

local notation "Xf" => (Bf × Bf × Bf)
local notation "X" => (A × A × A)

/-- The diagonal contribution to the finite trace coordinates. -/
def finiteDiagonalTuple (x : Bf) : Fin r → Af := finiteLevelTuple σ a c (x,0,0)

private theorem phase_compensation [IsSimpleRing B] (x₀ x y z : Bf)
    (hz : finitePlaneLinear σ c y z = finiteDiagonalTuple σ a c x - finiteDiagonalTuple σ a c x₀)
    (t : symmetricFrequency σ) :
    (Q t (0,(x,0,0)))⁻¹ = (Q t (0,(x₀,0,0)))⁻¹ * finitePlaneCharacter σ a t y z := by
  have ha : σ.baseChange Af (finiteLevel σ a) = finiteLevel σ a := by
    rw [finiteLevel, AlgebraInvolution.baseChange_tmul, sub_eq_zero.mp a.property]
    rfl
  have he (v : Xf) : traceLevelLift σ c Af (finiteLevelTuple σ a c v) = finiteFrameValue σ a v :=
    traceLevelLift_of_symmetric σ c Af (framePair_swap _ _ ha v v)
  have hv : finiteLevelTuple σ a c (x₀,y,z) = finiteLevelTuple σ a c (x,0,0) := by
    rw [← sub_add_cancel (finiteLevelTuple σ a c (x,0,0)) (finiteLevelTuple σ a c (x₀,0,0)),
        ← show finitePlaneLinear σ c y z = finiteLevelTuple σ a c (x,0,0) -
          finiteLevelTuple σ a c (x₀,0,0) from hz]
    change traceLevelLinear σ c Af (finiteFrameValue σ a _) = _ +
      traceLevelLinear σ c Af (finiteFrameValue σ a _)
    simp only [finiteFrameValue, finitePlaneLinear_apply, map_zero, zero_mul, add_zero, map_add]
    abel
  have hv' : finiteFrameValue σ a (x,0,0) = finiteFrameValue σ a (x₀,y,z) := by
    rw [← he, ← he (x₀,y,z), hv]
  change framePair (σ.baseChange Af) (finiteLevel σ a) (x,0,0) (x,0,0) =
    framePair (σ.baseChange Af) (finiteLevel σ a) (x₀,y,z) (x₀,y,z) at hv'
  unfold finitePlaneCharacter adelicFramePhase frameTraceValue
  rw [hv']
  simp only [framePair, Prod.fst_zero, Prod.snd_zero, map_zero, zero_mul, mul_zero, zero_add, add_zero]
  rw [← mul_inv, ← splitCharacter_add, add_zero, mul_add, map_add]

variable (μ : Measure (FiniteAdeles ℚ ⊗[ℚ] B)) [μ.IsAddHaarMeasure] (U : AddSubgroup (FiniteAdeles ℚ ⊗[ℚ] B))

private theorem character_period (hU : MeasurableSet (U : Set Bf)) (χ : Bf → Circle)
    (ha : ∀ x y, χ (x + y) = χ x * χ y) (x : Bf) (hx : x ∈ U) :
    (χ x : ℂ) * (∫ z in U, (χ z : ℂ) ∂μ) = ∫ z in U, (χ z : ℂ) ∂μ := by
  have he := integral_add_left_eq_self (μ := μ) ((U : Set Bf).indicator (fun z => (χ z : ℂ))) x
  have ht (z : Bf) : (U : Set Bf).indicator (fun w => (χ w : ℂ)) (x+z) =
      (χ x : ℂ) * (U : Set Bf).indicator (fun w => (χ w : ℂ)) z := by
    by_cases hz : z ∈ U
    · rw [indicator_of_mem (U.add_mem hx hz),indicator_of_mem hz,ha,Circle.coe_mul]
    · rw [indicator_of_notMem (mt (U.add_mem_cancel_left hx).mp hz),indicator_of_notMem hz,mul_zero]
  simp_rw [ht,integral_const_mul,integral_indicator hU] at he
  exact he

set_option maxHeartbeats 1000000 in
private theorem phase_scale [IsSimpleRing B] (hU : IsCompact (U : Set Bf)) {K : Set Bf} (hk : IsCompact K)
    (x₀ : Bf) (T : Set Bf)
    (h : ∀ x ∈ T, ∀ y ∈ K, finiteDiagonalTuple σ a c x - finiteDiagonalTuple σ a c x₀ ∈
      finitePlaneLinear σ c y '' (U : Set Bf)) (φ : SchwartzMap X ℂ) (t : symmetricFrequency σ) :
    ∃ C : ℂ, ∀ S ⊆ T, MeasurableSet S →
      framePhaseIntegral b σ a (planeRectangleTest S K U φ) t = (μ.real S : ℂ) * C := by
  obtain ⟨C,hC⟩ := framePhaseIntegral_planeRectangle σ a b μ U hU φ t
  let G := fun x : Bf => (((Q t (0,(x,0,0)))⁻¹ : Circle) : ℂ)
  let H := fun w : Bf × Bf => (finitePlaneCharacter σ a t w.1 w.2 : ℂ)
  let I := ∫ w in K ×ˢ (U : Set Bf), H w ∂μ.prod μ
  have hc : Continuous (fun w : Bf × Bf => finitePlaneCharacter σ a t w.1 w.2) :=
    ((continuous_adelicFramePhase σ a t).comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id'))).inv
  have hi : IntegrableOn H (K ×ˢ (U : Set Bf)) (μ.prod μ) :=
    (continuous_subtype_val.comp hc).continuousOn.integrableOn_compact (hk.prod hU)
  have he (x : Bf) (hx : x ∈ T) : G x * I = G x₀ * I := by
    unfold I
    rw [setIntegral_prod _ hi, ← integral_const_mul, ← integral_const_mul]
    apply setIntegral_congr_fun hk.measurableSet
    intro y hy
    obtain ⟨z,hz,he⟩ := h x hx y hy
    have hg : G x = G x₀ * H (y,z) := by
      unfold G H
      rw [phase_compensation σ a c x₀ x y z he, Circle.coe_mul]
    dsimp only
    rw [hg,mul_assoc]
    exact congrArg (G x₀ * ·) (character_period μ U hU.measurableSet _
      (finitePlaneCharacter_add σ a t y) z hz)
  refine ⟨C * (G x₀ * I), fun S hs hm => ?_⟩
  rw [hC S K hm hk.measurableSet]
  change C * ((∫ x in S, G x ∂μ) * I) = _
  rw [← integral_mul_const, setIntegral_congr_fun hm (g := fun _ => G x₀ * I)
    (fun x hx => he x (hs hx)),setIntegral_const,Complex.real_smul,mul_left_comm]

set_option maxHeartbeats 850000 in
private theorem constant_scale (hU : IsCompact (U : Set Bf)) {K : Set Bf} (hk : IsCompact K)
    (φ : SchwartzMap X ℂ) : ∃ C : ℂ, ∀ S : Set Bf, MeasurableSet S →
      (∫ z, planeRectangleTest S K U φ z ∂μ₀) = (μ.real S : ℂ) * C := by
  let dx : Measure X := addHaar
  let : dx.IsAddHaarMeasure := inferInstanceAs (addHaar (G := X)).IsAddHaarMeasure
  let ρ := dx.prod (μ.prod (μ.prod μ))
  let : (μ.prod μ).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (μ.prod (μ.prod μ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : ρ.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  obtain ⟨k, hk'⟩ : ∃ k : NNReal, μ₀ = k • ρ := ⟨_, isAddLeftInvariant_eq_smul μ₀ ρ⟩
  refine ⟨((k : ℝ) : ℂ) * (∫ v, φ v ∂dx) * ∫ _ in K ×ˢ (U : Set Bf), (1 : ℂ) ∂μ.prod μ,
    fun S hs => ?_⟩
  have he : (∫ z, planeRectangleTest S K U φ z ∂ρ) = (∫ v, φ v ∂dx) *
      ((∫ _ in S, (1 : ℂ) ∂μ) * ∫ _ in K ×ˢ (U : Set Bf), (1 : ℂ) ∂μ.prod μ) := by
    rw [← setIntegral_prod_mul, ← integral_indicator (hs.prod (hk.measurableSet.prod hU.measurableSet)),
      ← integral_prod_mul]
    apply integral_congr_ae
    refine ae_of_all _ ?_
    rintro ⟨v,x,y,z⟩
    by_cases h : (x,y,z) ∈ S ×ˢ K ×ˢ (U : Set Bf) <;>
      simp [planeRectangleTest,compactOpenFrameTest,h]
  rw [hk', integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul, he,
    setIntegral_const,Complex.real_smul]
  ring

variable [IsSimpleRing B]

set_option maxHeartbeats 900000 in
/-- If all differences from a fixed diagonal value can be compensated inside
the last subgroup at each middle point, the integral is proportional to the
Haar mass of the first factor on every compact open subset. -/
theorem IsFrameKernelLimit.scale_planeRectangle {ξ : Measure Z} {m : ℂ}
    (hl : IsFrameKernelLimit b σ a c ξ m)
    (hu : ∀ t : rationalLevels σ, t ≠ 0 → IsUnit (t : B)) (hsum : HasCompactOpenPhaseSums σ a b)
    (hc : IsCompact (U : Set Bf)) (ho : IsOpen (U : Set Bf))
    {K : Set Bf} (hk : IsCompact K) (hs : K ⊆ U)
    (x₀ : Bf) (T : Set Bf)
    (h : ∀ x ∈ T, ∀ y ∈ K, finiteDiagonalTuple σ a c x - finiteDiagonalTuple σ a c x₀ ∈
      finitePlaneLinear σ c y '' (U : Set Bf)) (φ : SchwartzMap X ℂ) (hφ : HasCompactSupport φ) :
    ∃ C : ℂ, ∀ S ⊆ T, IsCompact S → IsOpen S →
      (∫ z, planeRectangleTest S K U φ z ∂ξ) = (μ.real S : ℂ) * C := by
  obtain ⟨C,hC⟩ := constant_scale b μ U hc hk φ
  choose D hD using phase_scale σ a c b μ U hc hk x₀ T h φ
  refine ⟨m * (C + ∑' t, D t), fun S hS hsc hso => ?_⟩
  have he := IsFrameKernelLimit.integral_planeRectangle σ a c b hl hu hsum hsc hso U hc ho hk hs φ hφ
  rw [he.2, phaseIntegralSeries, hC S hsc.measurableSet]
  have hd : (∑' t, framePhaseIntegral b σ a (planeRectangleTest S K U φ) t) =
      (μ.real S : ℂ) * ∑' t, D t := by
    rw [← tsum_mul_left]
    exact tsum_congr fun t => hD t S hS hsc.measurableSet
  change m * (_ + ∑' t, framePhaseIntegral b σ a (planeRectangleTest S K U φ) t) = _
  rw [hd, ← mul_add, mul_left_comm]

end Langlands.Global.WeilSiegel
