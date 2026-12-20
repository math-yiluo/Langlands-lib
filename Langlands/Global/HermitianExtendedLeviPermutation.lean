import Langlands.Global.HermitianExtendedOperators

/-! # Rational changes of frame on extended Hermitian Wigner tests -/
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
open Langlands.Algebra

omit [Fintype ι] [Module.Finite ℚ D] in
private theorem right_apply (R : Type) [CommRing R] [Algebra ℚ R] (t : Dˣ) (x : planeSpaceOver ι D R) :
    extendedPlaneRight R t x = planeRight (1 ⊗ₜ[ℚ] (t : D)) x := rfl

omit [Module.Finite ℚ D] in
private theorem planePolar_levi (R : Type) [CommRing R] [Algebra ℚ R] (t : Dˣ)
    (x y : planeSpaceOver ι D R) :
    planePolar (θ.baseChange R) (fun i => (1 : R) ⊗ₜ[ℚ] c i) (extendedPlaneRight R t x)
      (extendedPlaneRight R (θ.units t⁻¹) y) =
    planePolar (θ.baseChange R) (fun i => (1 : R) ⊗ₜ[ℚ] c i) x y := by
  have he : (1 ⊗ₜ[ℚ] θ (↑t⁻¹ : D) : R ⊗[ℚ] D) * (1 ⊗ₜ[ℚ] θ (t : D)) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,← θ.apply_mul,t.mul_inv,θ.apply_one]
    rfl
  have he' : (1 ⊗ₜ[ℚ] (t : D) : R ⊗[ℚ] D) * (1 ⊗ₜ[ℚ] (↑t⁻¹ : D)) = 1 := by
    rw [Algebra.TensorProduct.tmul_mul_tmul,one_mul,t.mul_inv]
    rfl
  simp only [planePolar_apply,right_apply,θ.units_val,extendedFramePair_right_left,
    extendedFramePair_right_right,AlgebraInvolution.baseChange_tmul,θ.apply_apply,map_add]
  rw [regularTrace_mul_comm R _ _ (1 ⊗ₜ[ℚ] θ (↑t⁻¹ : D)), ← mul_assoc,he,one_mul,
    regularTrace_mul_comm R _ _ (1 ⊗ₜ[ℚ] (t : D)), ← mul_assoc,he',one_mul]

omit [Module.Finite ℚ D] in
theorem adelicPlanePairing_levi (t : Dˣ) (x y : Z) :
    P (adelicPlaneRight t x) (adelicPlaneRight (θ.units t⁻¹) y) = P x y :=
  congrArg₂ splitCharacter (planePolar_levi θ c ℝ t x.1 y.1) (planePolar_levi θ c Af t x.2 y.2)


theorem integral_adelicPlaneRight (t : Dˣ) (g : Z → ℂ) :
    (∫ x, g (adelicPlaneRight t x) ∂μ₀) = ∫ x, g x ∂μ₀ :=
  (measurePreserving_continuousPlaneRight e t).integral_comp
    (continuousPlaneRight t).toHomeomorph.measurableEmbedding g

theorem phaseWigner_planeLevi (t : Dˣ) (f : Z → ℂ) (x y : Z) :
    phaseWigner μ₀ P (f ∘ adelicPlaneRight t) x y =
      phaseWigner μ₀ P f (adelicPlaneRight t x) (adelicPlaneRight (θ.units t⁻¹) y) := by
  have h := phaseWigner_change μ₀ P f (adelicPlaneRight t).toAddMonoidHom
    (adelicPlaneRight (θ.units t⁻¹)) 1 (fun g => by simpa using integral_adelicPlaneRight e t g)
    (adelicPlanePairing_levi θ c t) x y
  simp only [one_smul] at h
  exact h

private def realRight (t : Dˣ) : X ≃L[ℝ] X :=
  LinearEquiv.toContinuousLinearEquiv {
    toLinearMap := realPlaneRightLinear t
    invFun := extendedPlaneRight ℝ t⁻¹
    left_inv := (extendedPlaneRight ℝ t).symm_apply_apply
    right_inv := (extendedPlaneRight ℝ t).apply_symm_apply }

private def finiteRight (t : Dˣ) : Xf ≃ₜ Xf where
  toEquiv := (extendedPlaneRight Af t).toEquiv
  continuous_toFun := by
    change Continuous (planeRight ((1:Af) ⊗ₜ[ℚ] (t : D)) (ι := ι))
    unfold planeRight
    fun_prop
  continuous_invFun := by
    change Continuous (planeRight ((1:Af) ⊗ₜ[ℚ] (↑t⁻¹ : D)) (ι := ι))
    unfold planeRight
    fun_prop

section Stability
variable {e θ c}
theorem IsPlaneWignerTest.levi {f : Z → ℂ} (h : IsPlaneWignerTest e θ c f) (t : Dˣ) :
    IsPlaneWignerTest e θ c (f ∘ adelicPlaneRight t) := by
  let s := θ.units t⁻¹
  let T : (X × X) ≃L[ℝ] (X × X) := (realRight t).prodCongr (realRight s)
  let U : (Xf × Xf) ≃ₜ (Xf × Xf) := (finiteRight t).prodCongr (finiteRight s)
  refine ⟨h.1.split (realRight t) (finiteRight t), h.2.transport id _
    (fun _ x _ => adelicPlaneRight t x) (fun _ _ y => adelicPlaneRight s y) ?_ ?_
    (max 1 ‖T.symm.toContinuousLinearMap‖) (le_max_left _ _) ?_⟩
  · intro _ x y
    exact (congrArg norm (phaseWigner_planeLevi e θ c t f x y)).le
  · intro K hK
    exact ⟨U.symm '' K, hK.image U.symm.continuous,
      fun _ x y hxy => ⟨U (x.2,y.2), hxy, U.symm_apply_apply _⟩⟩
  intro _ x y
  change ‖(x.1,y.1)‖ ≤ _ * ‖T (x.1,y.1)‖
  calc
    _ = ‖T.symm.toContinuousLinearMap (T (x.1,y.1))‖ := by rw [ContinuousLinearEquiv.coe_coe,T.symm_apply_apply]
    _ ≤ _ := T.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
end Stability

/-- Pullback by the inverse of rational right multiplication. -/
def planeWignerLevi (t : Dˣ) : G where
  toFun f := ⟨f.val ∘ adelicPlaneRight t⁻¹, f.property.levi t⁻¹⟩
  invFun f := ⟨f.val ∘ adelicPlaneRight t, f.property.levi t⟩
  left_inv f := Subtype.ext (funext fun x => congrArg f.val ((adelicPlaneRight t).symm_apply_apply x))
  right_inv f := Subtype.ext (funext fun x => congrArg f.val ((adelicPlaneRight t).apply_symm_apply x))

theorem planeWignerCovariant_levi (t : Dˣ) :
    PlaneWignerCovariant e θ c (planeWignerLevi e θ c t) (framePhaseLevi θ t) := by
  let L : Equiv.Perm (Z × Z) := (adelicPlaneRight t).toEquiv.prodCongr (adelicPlaneRight (θ.units t⁻¹)).toEquiv
  refine ⟨L,fun _ _ => rfl,?_⟩
  intro f p
  change ‖phaseWigner μ₀ P (f.val ∘ adelicPlaneRight t⁻¹) (adelicPlaneRight t p.1)
    (adelicPlaneRight (θ.units t⁻¹) p.2)‖ = _
  rw [phaseWigner_planeLevi, inv_inv,θ.units_inv]
  exact congrArg₂ (fun x y => ‖phaseWigner μ₀ P f.val x y‖)
    ((adelicPlaneRight t).symm_apply_apply _) ((adelicPlaneRight (θ.units t)).apply_symm_apply _)

end Langlands.Global.WeilSiegel
