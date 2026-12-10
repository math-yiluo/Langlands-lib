import Langlands.Representation.RealReductive.ComplexGeneralLinearCoordinatesStatement
import Langlands.Representation.RealReductive.ExponentialChartDifferential
import Langlands.Representation.Archimedean.ComplexGenericLargeReduction
import Langlands.Shimura.Unitary.DefinitePositivity

noncomputable section

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open Langlands.LinearLieGroup
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

set_option maxHeartbeats 600000 in
/-- Matrix units, exponential curves, and compact conjugation in the complex
general linear coordinates. -/
theorem complexGeneralLinearCoordinates : ComplexGeneralLinearCoordinatesStatement := by
  intro n R hR hdag
  let M := Matrix (Fin n) (Fin n) ℂ
  let eval : MatrixAlgebra n →+* M := Pi.evalRingHom _ ()
  let const : M →+* MatrixAlgebra n := Pi.constRingHom Unit M
  let := moduleNormedRing (MatrixAlgebra n)
  let := moduleNormedAlgebra (MatrixAlgebra n)
  have := moduleNormedRing_completeSpace (MatrixAlgebra n)
  have hunit (g : ComplexGroup n) : g ∈ R.maximalCompact ↔ matrixOf g ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [R.mem_maximalCompact_iff_dagger_mul_self, hR, hdag]
    have hg : IsUnit (matrixOf g) := (Units.map eval.toMonoidHom g).isUnit
    rw [hg.mem_unitary_iff_star_mul_self]
    have hs : compactInvolution n (g : MatrixAlgebra n) () = star (matrixOf g) :=
      signatureAdjoint_self_apply n _
    constructor
    · intro h
      have he := congrFun h ()
      change compactInvolution n (g : MatrixAlgebra n) () * matrixOf g = 1 at he
      rwa [hs] at he
    · intro h
      funext i
      cases i
      change compactInvolution n (g : MatrixAlgebra n) () * matrixOf g = 1
      rwa [hs]
  let eK : R.maximalCompact ≃* Matrix.unitaryGroup (Fin n) ℂ :=
    { toFun := fun k => ⟨matrixOf k, (hunit k).mp k.2⟩
      invFun := fun u => ⟨Units.map const.toMonoidHom (Unitary.toUnits u), (hunit _).mpr u.2⟩
      left_inv := fun k => Subtype.ext (Units.ext (funext fun i => by cases i; rfl))
      right_inv := fun u => Subtype.ext rfl
      map_mul' := fun k l => Subtype.ext rfl }
  let eR : R.lieAlgebra ≃ₗ[ℝ] M :=
    LinearEquiv.ofBijective ((LinearMap.proj ()).comp R.lieAlgebra.toSubmodule.subtype)
      ⟨fun X Y h => Subtype.ext (funext fun i => by cases i; exact h),
        fun Y => ⟨⟨const Y, R.mem_lieAlgebra.mpr fun t =>
          ⟨expUnit (MatrixAlgebra n) (t • const Y), by rw [hR, coe_expUnit]⟩⟩, rfl⟩⟩
  let EL : R.complexLieAlgebra ≃ₗ[ℂ] ℂ ⊗[ℝ] M := eR.baseChange ℝ ℂ _ _
  have hEL (z : ℂ) (X : R.lieAlgebra) :
      EL (z ⊗ₜ[ℝ] X) = z ⊗ₜ[ℝ] ((X : MatrixAlgebra n) ()) := by
    change (eR.baseChange ℝ ℂ _ _) (z ⊗ₜ[ℝ] X) = _
    rw [LinearEquiv.baseChange_tmul]
    rfl
  let eL : R.complexLieAlgebra ≃ₗ⁅ℂ⁆ ℂ ⊗[ℝ] M :=
    { __ := EL
      map_lie' := by
        intro X Y
        change EL ⁅X, Y⁆ = ⁅EL X, EL Y⁆
        induction X using TensorProduct.inductionOn with
        | add X X' hX hX' => simp only [add_lie, map_add, hX, hX']
        | tmul z X =>
          induction Y using TensorProduct.inductionOn with
          | add Y Y' hY hY' =>
            rw [lie_add (z ⊗ₜ[ℝ] X : ℂ ⊗[ℝ] ↥R.lieAlgebra) Y Y',
              map_add, hY, hY', map_add]
            exact (lie_add (EL (z ⊗ₜ[ℝ] X)) (EL Y) (EL Y')).symm
          | tmul w Y =>
            rw [LieAlgebra.ExtendScalars.bracket_tmul, hEL, hEL, hEL,
              LieAlgebra.ExtendScalars.bracket_tmul]
            rfl }
  let toFactors : (M × M) ≃ₐ[ℂ] HarrisUnitaryLieAlgebra n Bool :=
    { toFun := fun x => HarrisUnitaryLieAlgebra.mk (fun b => if b then x.2 else x.1)
      invFun := fun x => (x.matrices false, x.matrices true)
      left_inv := fun _ => rfl
      right_inv := fun x => HarrisUnitaryLieAlgebra.ext (funext fun b => by cases b <;> rfl)
      map_mul' := fun x y => HarrisUnitaryLieAlgebra.ext (funext fun b => by cases b <;> rfl)
      map_add' := fun x y => HarrisUnitaryLieAlgebra.ext (funext fun b => by cases b <;> rfl)
      commutes' := fun z => HarrisUnitaryLieAlgebra.ext (funext fun b => by cases b <;> rfl) }
  let splitting := (ComplexMatrix.complexEquiv n).trans toFactors
  let splitLie : (ℂ ⊗[ℝ] M) ≃ₗ⁅ℂ⁆ HarrisUnitaryLieAlgebra n Bool :=
    { __ := splitting.toLinearEquiv
      map_lie' := by
        intro X Y
        change splitting ⁅X, Y⁆ = ⁅splitting X, splitting Y⁆
        rw [ComplexGenericLarge.lie_eq_mul_sub, HarrisUnitaryLieAlgebra.lie_def,
          map_sub, map_mul, map_mul] }
  let eP := eL.trans splitLie
  have heP (z : ℂ) (X : R.lieAlgebra) :
      eP (z ⊗ₜ[ℝ] X) = z • complexification (X : MatrixAlgebra n) := by
    change toFactors (ComplexMatrix.complexEquiv n (EL (z ⊗ₜ[ℝ] X))) = _
    rw [hEL, ComplexMatrix.complexEquiv_tmul]
    apply HarrisUnitaryLieAlgebra.ext
    funext b
    cases b <;> rfl
  refine ⟨eK, eL, eP, fun _ => rfl, hEL, heP, ?_, ?_⟩
  · intro X
    refine ⟨show R.exp (0 • X) = 1 by rw [zero_smul, R.exp_zero], fun i j => ?_⟩
    let l : MatrixAlgebra n →ₗ[ℝ] ℂ :=
      { toFun := fun a => a () i j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let L := l.toContinuousLinearMap
    have h := L.hasFDerivAt.comp_hasDerivAt 0 (R.hasDerivAt_toUnits_exp_smul X)
    change HasDerivAt (fun t => (R.toUnits (R.exp (t • X)) : MatrixAlgebra n) () i j)
      ((X : MatrixAlgebra n) () i j) 0 at h
    rw [hasDerivAt_iff_isLittleO]
    simpa only [hR, matrixOf] using! h.isLittleO
  · intro k x
    have hmul (a b : MatrixAlgebra n) :
        complexification (a * b) = complexification a * complexification b := by
      apply HarrisUnitaryLieAlgebra.ext
      funext t
      cases t
      · rfl
      · exact (starRingEnd ℂ).mapMatrix.map_mul (a ()) (b ())
    induction x using TensorProduct.inductionOn with
    | tmul z X =>
      rw [R.pairAdjoint_tmul, heP, heP, R.coe_maximalCompactAdjoint, hR,
        hmul, hmul, mul_smul_comm, smul_mul_assoc]
    | add x y hx hy =>
      simp only [map_add, hx, hy, mul_add, add_mul]

end Langlands.RealReductive
