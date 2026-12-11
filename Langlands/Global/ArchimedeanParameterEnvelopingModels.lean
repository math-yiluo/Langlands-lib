import Langlands.Global.ArchimedeanOrbitDerivativeInterchange

/-! Enveloping derivatives of local smooth families in matrix coordinates. -/

noncomputable section

open Filter Set
open scoped Classical Topology ContDiff Matrix.Norms.Operator
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256

namespace Langlands.Global.ArchimedeanGL

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℂ B]
  [IsScalarTower ℝ ℂ B]

local notation "M" => ArchimedeanMatrix K r
local notation "G" => ArchimedeanGL K r
local notation "U" => EnvelopingAlgebra K r
local notation "extend" => coordinateExtension K r
local notation "act" => envelopingAction K r

/-- Every smooth family on an open product in matrix coordinates admits a smooth
model of its enveloping derivative in the matrix variable. After any continuous
linear scalar evaluation, the model computes the derivative of a smooth section
whose germ agrees with the evaluated family. -/
def ArchimedeanParameterEnvelopingModelsStatement : Prop :=
  have := ‹IsScalarTower ℝ ℂ B›;
  ∀ (s : Set X) (t : Set M), IsOpen s → IsOpen t →
    ∀ (F : X × M → B), ContDiffOn ℝ ∞ F (s ×ˢ t) →
      ∀ d : U, ∃ H : X × M → B, ContDiffOn ℝ ∞ H (s ×ˢ t) ∧
        ∀ x ∈ s, ∀ y : G, (y : M) ∈ t → ∀ (eval : B →L[ℂ] ℂ) (φ : SmoothFunctions K r),
          (fun z => eval (F (x, z))) =ᶠ[𝓝 (y : M)] extend φ →
          eval (H (x, (y : M))) = extend (act d φ) (y : M)

set_option maxHeartbeats 600000 in
theorem archimedeanParameterEnvelopingModels :
    ArchimedeanParameterEnvelopingModelsStatement (K := K) (r := r) (X := X) (B := B) := by
  intro s t hs ht F hF d
  induction d using enveloping_real_left_induction K r with
  | h1 =>
    refine ⟨F, hF, fun x _ y _ eval φ hφ => ?_⟩
    rw [envelopingAction_one]
    exact hφ.eq_of_nhds
  | hadd a b ha hb =>
    obtain ⟨A, hA, hAc⟩ := ha
    obtain ⟨B, hB, hBc⟩ := hb
    refine ⟨fun z => A z + B z, hA.add hB, fun x hx y hy eval φ hφ => ?_⟩
    simp only [map_add, hAc x hx y hy eval φ hφ, hBc x hx y hy eval φ hφ,
      coordinateExtension_apply, LinearMap.add_apply]
    rfl
  | hsmul c a ha =>
    obtain ⟨A, hA, hAc⟩ := ha
    refine ⟨fun z => c • A z, contDiffOn_const.smul hA, fun x hx y hy eval φ hφ => ?_⟩
    simp only [map_smul, hAc x hx y hy eval φ hφ, coordinateExtension_apply, LinearMap.smul_apply]
    rfl
  | hgen Y a ha =>
    obtain ⟨A, hA, hAc⟩ := ha
    let direction (z : X × M) : X × M := (0, z.2 * realLieAlgebraToMatrix K r Y)
    have hdir : ContDiff ℝ ∞ direction :=
      contDiff_const.prodMk (contDiff_snd.mul contDiff_const)
    refine ⟨fun z => fderiv ℝ A z (direction z),
      (hA.fderiv_of_isOpen (hs.prod ht) (by simp)).clm_apply hdir.contDiffOn, ?_⟩
    intro x hx y hy eval φ hφ
    have heq : (fun z => eval (A (x, z))) =ᶠ[𝓝 (y : M)] extend (act a φ) := by
      filter_upwards [ht.mem_nhds hy,
        (isOpen_matrixUnitDomain K r).mem_nhds (show (y : M) ∈ matrixUnitDomain K r from ⟨y, rfl⟩),
        hφ.eventuallyEq_nhds] with z hzt hzu hz
      obtain ⟨u, rfl⟩ := hzu
      exact hAc x hx u hzt eval φ hz
    have hAt : DifferentiableAt ℝ A (x, (y : M)) :=
      (hA.contDiffAt ((hs.prod ht).mem_nhds ⟨hx, hy⟩)).differentiableAt (by simp)
    let v := (y : M) * realLieAlgebraToMatrix K r Y
    let e := eval.restrictScalars ℝ
    have hAslice : DifferentiableAt ℝ (fun z => A (x, z)) (y : M) :=
      hAt.comp (y : M) ((differentiableAt_const x).prodMk differentiableAt_id)
    have heval : fderiv ℝ (fun z => e (A (x, z))) (y : M) v =
        e (fderiv ℝ (fun z => A (x, z)) (y : M) v) := by
      rw [fderiv_fun_comp (y : M) e.differentiableAt hAslice, ContinuousLinearMap.fderiv]
      rfl
    change e (fderiv ℝ A (x, (y : M)) (0, v)) = _
    rw [← Langlands.Analysis.fderiv_snd_slice_apply hAt, ← heval]
    change fderiv ℝ (fun z => eval (A (x, z))) (y : M) v = _
    rw [heq.fderiv_eq, envelopingAction_mul,
      coordinateExtension_apply, envelopingAction_real_generator_apply,
      ContinuousMulEquiv.apply_symm_apply]

end Langlands.Global.ArchimedeanGL
