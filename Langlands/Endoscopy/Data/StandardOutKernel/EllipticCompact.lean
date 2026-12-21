import Langlands.Endoscopy.Generic.Semisimple
import Langlands.Representation.Whittaker.Iwasawa
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Algebra.MvPolynomial

/-! # A compact subgroup of `Ĝ` containing an elliptic element -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Data.StandardOutKernel

open Matrix Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter

variable {W : Type*} [Group W]

/-- A polynomial in the entries of an invertible matrix is continuous on `GL_n(ℂ)`. -/
private theorem continuous_eval_entries {n : ℕ} (p : MvPolynomial (Fin n × Fin n) ℂ) :
    Continuous fun x : ComplexGL n => MvPolynomial.eval (fun ij => x.val ij.1 ij.2) p :=
  (MvPolynomial.continuous_eval p).comp
    (continuous_pi fun ij => (Units.continuous_val.matrix_elem ij.1 ij.2))

/-- The dual group of an algebraic matrix model is closed in `GL_n(ℂ)`. -/
theorem isClosed_dual {L : MatrixLGroup W} (hL : L.Algebraic) :
    IsClosed (L.dual : Set (ComplexGL L.n)) := by
  have h : (L.dual : Set (ComplexGL L.n)) =
      ⋂ p ∈ {p : MvPolynomial (Fin L.n × Fin L.n) ℂ |
        ∀ y ∈ L.dual, MvPolynomial.eval (fun ij => y.val ij.1 ij.2) p = 0},
        (fun x : ComplexGL L.n => MvPolynomial.eval (fun ij => x.val ij.1 ij.2) p) ⁻¹' {0} := by
    ext x
    simp only [SetLike.mem_coe, Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]
    exact ⟨fun hx p hp => hp x hx, hL x⟩
  rw [h]
  exact isClosed_biInter fun p _ => isClosed_singleton.preimage (continuous_eval_entries p)

/-- The homomorphism `z ↦ Q diag(z) Q⁻¹` from the compact torus `(S¹)ⁿ` to `GL_n(ℂ)`. -/
def circleDiagonal {n : ℕ} (Q : ComplexGL n) : (Fin n → Circle) →* ComplexGL n :=
  (MulAut.conj Q).toMonoidHom.comp (GeneralLinear.Iwasawa.diagonalUnits.comp
    (MonoidHom.pi fun i => Circle.toUnits.comp (Pi.evalMonoidHom (fun _ => Circle) i)))

theorem circleDiagonal_val {n : ℕ} (Q : ComplexGL n) (z : Fin n → Circle) :
    (circleDiagonal Q z).val = Q.val * diagonal (fun i => (z i : ℂ)) * Q⁻¹.val := by
  simp [circleDiagonal, MulAut.conj_apply, Units.val_mul,
    GeneralLinear.Iwasawa.diagonalUnits_val, MonoidHom.pi_apply, Circle.toUnits_apply]

theorem continuous_circleDiagonal {n : ℕ} (Q : ComplexGL n) : Continuous (circleDiagonal Q) := by
  have hval : Continuous fun z => (circleDiagonal Q z).val := by
    simp only [circleDiagonal_val]
    refine (continuous_const.matrix_mul (Continuous.matrix_diagonal ?_)).matrix_mul
      continuous_const
    exact continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  refine Units.continuous_iff.mpr ⟨hval, ?_⟩
  simp only [← map_inv]
  exact hval.comp continuous_inv

/-- An element `Q diag(μ) Q⁻¹` of the dual group of an algebraic matrix model with all
`|μᵢ| = 1` lies in a compact subgroup of `Ĝ`, namely `Ĝ ∩ Q (S¹)ⁿ Q⁻¹`. -/
theorem exists_compact_subgroup_of_elliptic {L : MatrixLGroup W} (hL : L.Algebraic)
    (Q : ComplexGL L.n) (mu : Fin L.n → ℂˣ) (hmu : ∀ i, ‖(mu i : ℂ)‖ = 1)
    {s' : ComplexGL L.n} (hs' : s' ∈ L.dual)
    (hs'Q : s'.val = Q.val * diagonal (fun i => (mu i : ℂ)) * Q⁻¹.val) :
    ∃ H : Subgroup (ComplexGL L.n), IsCompact (H : Set (ComplexGL L.n)) ∧ H ≤ L.dual ∧
      s' ∈ H := by
  refine ⟨(circleDiagonal Q).range ⊓ L.dual, ?_, inf_le_right, ?_, hs'⟩
  · rw [Subgroup.coe_inf, MonoidHom.coe_range]
    exact (isCompact_range (continuous_circleDiagonal Q)).inter_right (isClosed_dual hL)
  · obtain ⟨z, hz⟩ : ∃ z : Fin L.n → Circle, ∀ i, (z i : ℂ) = mu i :=
      ⟨fun i => ⟨_, mem_sphere_zero_iff_norm.mpr (hmu i)⟩, fun i => rfl⟩
    refine ⟨z, Units.ext ?_⟩
    rw [circleDiagonal_val, hs'Q]
    simp only [hz]

end Langlands.Endoscopy.Data.StandardOutKernel
