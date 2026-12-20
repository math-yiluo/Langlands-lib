import Langlands.Global.HermitianExtendedLeviPermutation

/-! # Quadratic modulation on extended Hermitian Wigner tests -/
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

variable (θ : AlgebraInvolution ℚ D) (c : ι → D)
local notation "P" => adelicPlanePairing θ c
local notation "μ₀" => planeHaar e
local notation "FT" => phaseFourier μ₀ P
local notation "p₀" => (planeBlockIndex θ ι + 2 * finrank ℝ θ.realSkew)
local notation "Z₃" => ((A × A × A) × (F × F × F))
local notation "H" => FramePhasePerm (B := D)
local notation "W" => PlaneWignerSpace e θ c
local notation "G" => Equiv.Perm W
open Langlands.Algebra RankinSelbergGlobal.SchwartzBruhatProof

private theorem traceValue_sub {R E : Type} [CommRing R] [Ring E] [Algebra R E]
    (τ : AlgebraInvolution R E) (a : ι → E) (t : E) (ht : τ t = t)
    (x z : (ι → E) × E × E) :
    planeTraceValue τ a t (z - x) = planeTraceValue τ a t z + planeTraceValue τ a t x +
      -planePolar τ a x (planeRight t z) := by
  have he : planeTraceValue τ a t (-x) = planeTraceValue τ a t x := by
    have hm : extendedFrameBilinear τ a (-x) (-x) = extendedFrameBilinear τ a x x := by
      simp only [map_neg,LinearMap.neg_apply,neg_neg]
    change extendedFramePair τ a (-x) (-x) = extendedFramePair τ a x x at hm
    rw [planeTraceValue,hm,planeTraceValue]
  rw [sub_eq_neg_add,planeTraceValue_add _ _ ht,he,map_neg,LinearMap.neg_apply,
    add_comm (planeTraceValue τ a t x)]

variable (hc : ∀ i, θ (c i) = c i)
include hc in
omit [Module.Finite ℚ D] in
theorem planeValueOver_fixed (R : Type) [CommRing R] [Algebra ℚ R] (x : planeSpaceOver ι D R) :
    θ.baseChange R (planeValueOver θ c R x) = planeValueOver θ c R x := by
  have hs (i : ι) : θ.baseChange R ((1:R) ⊗ₜ[ℚ] c i) = (1:R) ⊗ₜ[ℚ] c i := by
    rw [AlgebraInvolution.baseChange_tmul,hc]
  simp [planeValueOver,extendedFramePair,diagonalPair_swap (θ.baseChange R) _ hs,
    AlgebraInvolution.apply_mul,add_comm]

variable (u : Dual ℝ (ℝ ⊗[ℚ] D)) (v : Dual (FiniteAdeles ℚ) (FiniteAdeles ℚ ⊗[ℚ] D))

/-- Split character of the extended value with the real parameter in cycles. -/
def planeModulationCharacter (p : Z) : Circle :=
  splitCharacter (u (planeValueOver θ c ℝ p.1)) (v (planeValueOver θ c Af p.2))

/-- Pointwise multiplication by the split quadratic character. -/
def adelicPlaneModulation (f : Z → ℂ) (p : Z) : ℂ :=
  f p * (planeModulationCharacter θ c u v p : ℂ)

theorem continuous_planeModulationCharacter : Continuous (planeModulationCharacter θ c u v) :=
  continuous_splitCharacter (u.toContinuousLinearMap.continuous.comp
    ((continuous_planeValueOver θ c ℝ).comp continuous_fst))
    ((IsModuleTopology.continuous_of_linearMap v).comp ((continuous_planeValueOver θ c Af).comp continuous_snd))

omit [Module.Finite ℚ D] in
private theorem modulation_cancel (f : Z → ℂ) :
    adelicPlaneModulation θ c (-u) (-v) (adelicPlaneModulation θ c u v f) = f := by
  funext x
  simp only [adelicPlaneModulation,planeModulationCharacter,LinearMap.neg_apply,splitCharacter_neg,
    mul_assoc,← Circle.coe_mul,mul_inv_cancel,Circle.coe_one,mul_one]

omit [Module.Finite ℚ D] in
theorem adelicPlaneModulation_box (U : Set Xf) (t : ℝˣ) (φ : X → ℂ) :
    adelicPlaneModulation θ c ((2 * Real.pi)⁻¹ • u) 0 (adelicPlaneDilation θ t (planeBoxTest U φ)) =
      planeBoxTest U (realPlaneAction θ c t u φ) := by
  funext p
  have he (x : A) : unitExp (((2 * Real.pi)⁻¹ • u) x) = realModulation x u := by
    change realModulation x ((2 * Real.pi) • ((2 * Real.pi)⁻¹ • u)) = _
    rw [smul_inv_smul₀ (by positivity : 2 * Real.pi ≠ 0)]
  simp only [adelicPlaneModulation,planeModulationCharacter,LinearMap.zero_apply,splitCharacter_real,he]
  by_cases hp : p.2 ∈ U <;>
    simp [adelicPlaneDilation,
      planeBoxTest,realPlaneAction,indicator,hp]

variable [IsSimpleRing D] {r : ℕ} (b : Basis (Fin r) ℚ (rationalLevels θ))

/-- The frequency increment from the polar term of the quadratic character. -/
def planeModulationShift (x : Z) : Z :=
  (planeRight (frameModulationParameter θ b ℝ u) x.1,
    planeRight (frameModulationParameter θ b Af v) x.2)

include hc in
theorem planeModulationCharacter_sub (x z : Z) :
    planeModulationCharacter θ c u v (z - x) = planeModulationCharacter θ c u v z *
      planeModulationCharacter θ c u v x * (P x (planeModulationShift θ u v b z))⁻¹ := by
  have he (y : Z) : planeModulationCharacter θ c u v y =
      splitCharacter (planeTraceValue (θ.baseChange ℝ) (fun i => (1:ℝ) ⊗ₜ[ℚ] c i)
        (frameModulationParameter θ b ℝ u) y.1)
        (planeTraceValue (θ.baseChange Af) (fun i => (1:Af) ⊗ₜ[ℚ] c i)
          (frameModulationParameter θ b Af v) y.2) := by
    exact congrArg₂ splitCharacter
      (frameModulationParameter_trace θ b ℝ u (planeValueOver_fixed θ c hc ℝ y.1)).symm
      (frameModulationParameter_trace θ b Af v (planeValueOver_fixed θ c hc Af y.2)).symm
  simp only [he,Prod.fst_sub,Prod.snd_sub,traceValue_sub _ _ _ (frameModulationParameter_symmetric θ b ℝ u),
    traceValue_sub _ _ _ (frameModulationParameter_symmetric θ b Af v),splitCharacter_add,splitCharacter_neg]
  rfl

include hc in
theorem phaseWigner_planeModulation (f : Z → ℂ) (x y : Z) :
    phaseWigner μ₀ P (adelicPlaneModulation θ c u v f) x y =
      (planeModulationCharacter θ c u v x : ℂ) * phaseWigner μ₀ P f x (y - planeModulationShift θ u v b x) :=
  phaseWigner_quadratic μ₀ P f (adelicPlanePairing_add_right θ c) _ _
    (planeModulationCharacter_sub θ c hc u v b) x y

private def inverseRealShear (t : A) : (X × X) →ₗ[ℝ] (X × X) where
  toFun p := (p.1, p.2 + planeRight t p.1)
  map_add' x y := by simp [planeRight_add,add_add_add_comm]
  map_smul' k x := by ext <;> simp [planeRight,smul_add]

omit [IsSimpleRing D] in
private theorem inverseShear_bound (t : A) : ∃ C : ℝ, 1 ≤ C ∧
    ∀ x y : X, ‖(x,y)‖ ≤ C * ‖(x,y - planeRight t x)‖ := by
  let T := (inverseRealShear (ι := ι) t).toContinuousLinearMap
  refine ⟨max 1 ‖T‖,le_max_left _ _,fun x y => ?_⟩
  have he : T (x,y - planeRight t x) = (x,y) := Prod.ext rfl (sub_add_cancel _ _)
  exact le_trans (he ▸ T.le_opNorm (x,y - planeRight t x) : ‖(x,y)‖ ≤ ‖T‖ * ‖(x,y - planeRight t x)‖)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))

section Stability
variable {e θ c}
include hc b in
theorem IsPlaneWignerTest.modulation {f : Z → ℂ} (h : IsPlaneWignerTest e θ c f) :
    IsPlaneWignerTest e θ c (adelicPlaneModulation θ c u v f) := by
  obtain ⟨C,hC,hb⟩ := inverseShear_bound (ι := ι) (frameModulationParameter θ b ℝ u)
  refine ⟨isPlaneRowTest_of_decay e (h.1.1.mul (continuous_subtype_val.comp
    (continuous_planeModulationCharacter θ c u v))) ?_, h.2.transport id _ (fun _ x _ => x)
    (fun _ x y => y - planeModulationShift θ u v b x) ?_ ?_ C hC (fun _ x y => hb x.1 y.1)⟩
  · have hd := hasTestDecay_of_planeRow e h.1.2.2
    unfold HasTestDecay at *
    refine hd.pullback id _ _ _ (fun K hK => ⟨K,hK,fun _ h' => h'⟩) ?_ 1 le_rfl (fun _ => by simp)
    intro j
    simp [adelicPlaneModulation]
  · intro _ x y
    rw [phaseWigner_planeModulation e θ c hc u v b f x y,norm_mul,Circle.norm_coe,one_mul]
  intro K hK
  let S := fun p : Xf × Xf => (p.1,p.2 + planeRight (frameModulationParameter θ b Af v) p.1)
  refine ⟨S '' K,hK.image (by unfold S planeRight; fun_prop),fun _ x y hxy => ⟨_,hxy,?_⟩⟩
  exact Prod.ext rfl (sub_add_cancel _ _)
end Stability

/-- Quadratic modulation with inverse given by the opposite parameters. -/
def planeWignerModulation (hc : ∀ i, θ (c i) = c i) (b : Basis (Fin r) ℚ (rationalLevels θ))
    (u : Dual ℝ A) (v : Dual Af F) : G where
  toFun f := ⟨adelicPlaneModulation θ c u v f.val, f.property.modulation hc u v b⟩
  invFun f := ⟨adelicPlaneModulation θ c (-u) (-v) f.val, f.property.modulation hc (-u) (-v) b⟩
  left_inv f := Subtype.ext (modulation_cancel θ c u v f.val)
  right_inv f := Subtype.ext (by simpa only [neg_neg] using modulation_cancel θ c (-u) (-v) f.val)

theorem planeWignerCovariant_modulation :
    PlaneWignerCovariant e θ c (planeWignerModulation e θ c hc b u v)
      (framePhaseShear (frameModulationShift θ b u v)) := by
  let L : Equiv.Perm (Z × Z) := {
    toFun p := (p.1,p.2 + planeModulationShift θ u v b p.1)
    invFun p := (p.1,p.2 - planeModulationShift θ u v b p.1)
    left_inv p := by simp
    right_inv p := by simp }
  refine ⟨L,fun _ _ => rfl,?_⟩
  rintro f ⟨x,y⟩
  change ‖phaseWigner μ₀ P (adelicPlaneModulation θ c u v f.val) x
    (y + planeModulationShift θ u v b x)‖ = _
  rw [phaseWigner_planeModulation e θ c hc u v b,add_sub_cancel_right,norm_mul,Circle.norm_coe,one_mul]

end Langlands.Global.WeilSiegel
