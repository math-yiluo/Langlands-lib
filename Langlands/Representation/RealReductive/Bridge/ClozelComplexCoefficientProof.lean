import Langlands.Representation.RealReductive.Bridge.ClozelComplexCoefficientStatement
import Langlands.Representation.RealReductive.UnitaryEulerPoincare.SignComplex
import Langlands.Shimura.Unitary.HarrisCompactPlaceAction

noncomputable section
namespace Langlands.RealReductive.Bridge
open Langlands.Shimura Langlands.Shimura.ClozelRealPlace Langlands.Archimedean
  Langlands.Representation.GLHighestWeight UnitaryEulerPoincare
open scoped Matrix Kronecker
attribute [local instance 100] LieRing.ofAssociativeRing

variable {m p : ℕ} (κ : Fin (m + 1) → ℤ) (σ : AlgebraInvolution ℝ (MatrixAlgebra (m + 1)))

open scoped Matrix.Norms.Operator in
private theorem inverse_entry {c : ℝ → ComplexGroup (m + 1)} {X : MatrixAlgebra (m + 1)}
    (hc : IsComplexTangent c X) (i j : Fin (m + 1)) :
    HasDerivAt (fun t => matrixOf (c t)⁻¹ i j) (-(X () i j)) 0 := by
  let A := Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ
  let : CompleteSpace A := inferInstanceAs (CompleteSpace (Fin (m + 1) → Fin (m + 1) → ℂ))
  let B : (Fin (m + 1) → Fin (m + 1) → ℂ) →L[ℝ] A :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap.toContinuousLinearMap
  have hd : HasDerivAt (fun t => matrixOf (c t)) (X ()) 0 :=
    B.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (hc.2 i))
  have hi := (hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : Aˣ)).comp_hasDerivAt_of_eq 0 hd
    (show (↑(1 : Aˣ) : A) = matrixOf (c 0) by rw [hc.1]; rfl)
  simp only [Function.comp_def, _root_.neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    inv_one, Units.val_one, one_mul, mul_one] at hi
  have he (t : ℝ) : Ring.inverse (matrixOf (c t)) = matrixOf (c t)⁻¹ :=
    Ring.inverse_unit (Units.map (Pi.evalRingHom (fun _ : Unit => A) ()).toMonoidHom (c t))
  simp only [he] at hi
  let E : A →L[ℝ] ℂ := (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap
  exact E.hasFDerivAt.comp_hasDerivAt 0 hi

private theorem tensor_derivative
    (hσ : ∀ X : MatrixAlgebra (m + 1),
      σ X () = signatureMatrix (m + 1) p * star (X ()) * signatureMatrix (m + 1) p)
    {c : ℝ → ComplexGroup (m + 1)} {X : MatrixAlgebra (m + 1)} (hc : IsComplexTangent c X)
    (x y : Fin (modelDim κ) × Fin (modelDim κ)) :
    HasDerivAt (fun t => tensorHom κ σ p (c t) x y)
      (tensorLieMatrix κ (complexification X) x y) 0 := by
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  have hd (a b : Fin (m + 1)) : HasDerivAt (fun t => matrixOf (dualHom σ p (c t)) a b)
      ((-revTranspose ((X ()).map (starRingEnd ℂ))) a b) 0 := by
    simp only [matrixOf_dualHom_apply σ hσ]
    exact ((inverse_entry hc b.rev a.rev).star).congr_deriv (by simp [revTranspose])
  have h0 : dualHom σ p (c 0) = 1 := by rw [hc.1, map_one]
  have h1 := hasDerivAt_modelHom κ (γ := c) hc.1 hc.2 x₁ y₁
  have h2 := hasDerivAt_modelHom κ (γ := fun t => dualHom σ p (c t)) h0 hd x₂ y₂
  have h := h1.mul h2
  rw [h0, hc.1, map_one, Units.val_one] at h
  refine h.congr_deriv ?_
  simp [tensorLieMatrix, complexification, Matrix.one_apply]

private theorem continuous_tensor (p : ℕ) : Continuous (tensorHom κ σ p) := by
  have hθ : Continuous σ.inverseUnits := Units.continuous_iff.mpr
    ⟨σ.linear.continuous_of_finiteDimensional.comp Units.continuous_coe_inv,
      σ.linear.continuous_of_finiteDimensional.comp Units.continuous_val⟩
  have hd : Continuous (dualHom σ p) :=
    (continuous_const.mul hθ).mul continuous_const
  have hm : Continuous (modelHom κ) := by
    refine (continuous_hwTwist (modelExp κ) (modelShift κ)).comp ?_
    apply continuous_pi
    intro i
    exact Units.continuous_iff.mpr ⟨(continuous_apply i).comp Units.continuous_val,
      (continuous_apply i).comp (Units.continuous_val.comp continuous_inv)⟩
  have hv := Units.continuous_val.comp hm
  apply continuous_matrix
  rintro ⟨i,j⟩ ⟨k,l⟩
  exact (hv.matrix_elem i k).mul ((hv.comp hd).matrix_elem j l)

section Transport
variable {ι G : Type} [Fintype ι] [DecidableEq ι] [Group G] [TopologicalSpace G]
local notation "H" => EuclideanSpace ℂ ι

private def liftMatrix (A : Matrix ι ι ℂ) : H →L[ℂ] H :=
  LinearMap.toContinuousLinearMap ((WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.conj (Matrix.toLin' A))

private theorem lift_mul (A B : Matrix ι ι ℂ) :
    liftMatrix (A * B) = liftMatrix A ∘L liftMatrix B := by
  ext x : 1
  exact congrArg (WithLp.toLp 2) (Matrix.mulVec_mulVec (WithLp.ofLp x) A B).symm

private theorem lift_one : liftMatrix (1 : Matrix ι ι ℂ) = ContinuousLinearMap.id ℂ H := by
  ext x : 1
  exact congrArg (WithLp.toLp 2) (Matrix.one_mulVec (WithLp.ofLp x))

private abbrev matrixHilbert (ρ : G →* Matrix ι ι ℂ) (hρ : Continuous ρ) :
    HilbertRepresentation.{0,0} G where
  Space := H
  action := { toFun := fun g => liftMatrix (ρ g)
              map_one' := by rw [map_one]; exact lift_one
              map_mul' := fun g h => by rw [map_mul]; exact lift_mul _ _ }
  continuous_action := by
    change Continuous fun z : G × H => WithLp.toLp 2 (ρ z.1 *ᵥ WithLp.ofLp z.2)
    exact (PiLp.continuous_toLp 2 _).comp
      ((hρ.comp continuous_fst).matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp continuous_snd))

private theorem lift_deriv {A : ℝ → Matrix ι ι ℂ} {B : Matrix ι ι ℂ}
    (hd : ∀ i j, HasDerivAt (fun t => A t i j) (B i j) 0) (v : H) :
    HasDerivAt (fun t => liftMatrix (A t) v) (liftMatrix B v) 0 := by
  let e : (ι → ℂ) →L[ℝ] H :=
    ((WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  have hv : HasDerivAt (fun t => A t *ᵥ WithLp.ofLp v) (B *ᵥ WithLp.ofLp v) 0 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_linear_mulVec hd _ (LinearMap.proj i)
  exact e.hasFDerivAt.comp_hasDerivAt 0 hv
end Transport

set_option maxHeartbeats 1000000 in
theorem clozelComplexCoefficient : ClozelComplexCoefficientStatement := by
  intro n hn p σ hσ κ hκ
  obtain _ | m := n
  · omega
  let ι := Fin (modelDim κ) × Fin (modelDim κ)
  let e : (ι → ℂ) ≃ₗ[ℂ] EuclideanSpace ℂ ι := (WithLp.linearEquiv 2 ℂ (ι → ℂ)).symm
  let F := matrixHilbert (tensorHom κ σ p) (continuous_tensor κ σ p)
  let ξ := e.lieConj.toLieHom.comp (tensorLie κ)
  have he (X : HarrisUnitaryLieAlgebra (m + 1) Bool) (x : ι → ℂ) :
      ξ X (e x) = e (tensorLie κ X x) := by
    change e (tensorLie κ X (e.symm (e x))) = _
    rw [e.symm_apply_apply]
  refine ⟨F, inferInstanceAs (FiniteDimensional ℂ (EuclideanSpace ℂ ι)), ξ, ?_, ?_, ?_,
    liftMatrix (twistMatrix κ p), ?_, ?_⟩
  · obtain ⟨h, hirr⟩ := tensorLie_irreducible κ
    refine ⟨e.injective.nontrivial, fun W hW => ?_⟩
    have hinv : ∀ X, ∀ x ∈ W.comap e.toLinearMap, tensorLie κ X x ∈ W.comap e.toLinearMap := by
      intro X x hx
      change e (tensorLie κ X x) ∈ W
      rw [← he]
      exact hW X _ hx
    have hmap := Submodule.map_comap_eq_of_surjective (f := e.toLinearMap) e.surjective W
    rcases hirr _ hinv with hbot | htop
    · left
      rw [← hmap, hbot, Submodule.map_bot]
    · right
      rw [← hmap, htop, Submodule.map_top, LinearMap.range_eq_top.mpr e.surjective]
  · obtain ⟨v, hv, hupper, hdiag⟩ := tensorLie_highestWeight κ hκ
    refine ⟨e v, (map_ne_zero_iff e e.injective).mpr hv, ?_, ?_⟩
    · intro X hX
      rw [he, hupper X hX, map_zero]
    · intro X hX
      rw [he, hdiag X hX, map_smul]
  · intro c X hc x
    exact lift_deriv (A := fun t => tensorHom κ σ p (c t)) (tensor_derivative κ σ hσ hc) x
  · intro g
    exact (lift_mul _ _).symm.trans ((congrArg liftMatrix
      (twistMatrix_mul_tensorHom κ (p := p) σ g)).trans (lift_mul _ _))
  · rw [← lift_mul, twistMatrix_mul_twistMatrix, lift_one]

end Langlands.RealReductive.Bridge
