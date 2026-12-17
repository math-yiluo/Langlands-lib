import Langlands.Endoscopy.Parameter.ParityComparisonStatement
import Langlands.Endoscopy.Parameter.Tensor
import Langlands.Group.GL.Maps
import Mathlib.GroupTheory.Abelianization.Defs

/-! # Ordinary duals, determinants and character twists of local GL parameters -/

noncomputable section
namespace Langlands.Endoscopy.Parameter
open Matrix LocalKind Polynomial

universe u
variable {W : Type u} [Group W] [TopologicalSpace W] {n : ℕ} {k : LocalKind}

private theorem semisimple_transpose {X : Matrix (Fin n) (Fin n) ℂ}
    (h : Module.End.IsSemisimple (toLin' X)) : Module.End.IsSemisimple (toLin' Xᵀ) := by
  let p := minpoly ℂ (toLin' X)
  have hp : aeval X p = 0 := by
    apply (toLinAlgEquiv' (n := Fin n) (R := ℂ)).injective
    rw [map_zero, ← aeval_algHom_apply]
    exact minpoly.aeval _ _
  have ht : aeval Xᵀ p = 0 := by
    rw [← transpose_zero (m := Fin n) (n := Fin n) (α := ℂ), ← hp]
    simp only [aeval_eq_sum_range, transpose_sum, transpose_smul, transpose_pow]
  change Module.End.IsSemisimple (toLinAlgEquiv' Xᵀ)
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero h.minpoly_squarefree
  rw [aeval_algHom_apply, ht, map_zero]

private theorem eval_inv (p : MvPolynomial (Fin 2 × Fin 2) ℂ) :
    ∃ q : MvPolynomial (Fin 2 × Fin 2) ℂ, ∀ d : SL₂,
      MvPolynomial.eval (entries d⁻¹) p = MvPolynomial.eval (entries d) q := by
  let x : Fin 2 → Fin 2 → MvPolynomial (Fin 2 × Fin 2) ℂ := fun i j => MvPolynomial.X (i,j)
  let v : Fin 2 × Fin 2 → MvPolynomial (Fin 2 × Fin 2) ℂ :=
    fun i => !![x 1 1, -x 0 1; -x 1 0, x 0 0] i.1 i.2
  refine ⟨MvPolynomial.eval₂ MvPolynomial.C v p, fun d => ?_⟩
  have hv : (fun i => MvPolynomial.eval (entries d) (v i)) = entries d⁻¹ := by
    funext ⟨i,j⟩
    rw [SpecialLinearGroup.SL2_inv_expl]
    fin_cases i <;> fin_cases j <;> simp [v, x, entries]
  have hc : (MvPolynomial.eval (entries d)).comp MvPolynomial.C = RingHom.id ℂ := by
    ext
    simp
  rw [MvPolynomial.eval_eval₂, hc, hv, MvPolynomial.eval₂_id]

/-- Ordinary complex linear contragredient on the whole Langlands group. -/
def dualL (φ : LRep k W n) : LRep k W n := by
  refine ⟨(GeneralLinear.inverseTranspose n ℂ).toMonoidHom.comp φ.val, ?_,
    (GeneralLinear.continuous_inverseTranspose n ℂ).comp φ.property.2.1, ?_⟩
  · intro w
    change Module.End.IsSemisimple (toLin' (((φ.val (weilIn k W w))⁻¹).val)ᵀ)
    rw [← map_inv, ← map_inv]
    exact semisimple_transpose (φ.property.1 w⁻¹)
  · intro i j
    obtain ⟨p,hp⟩ := φ.property.2.2 j i
    obtain ⟨q,hq⟩ := eval_inv p
    refine ⟨q, fun d => ?_⟩
    change ((φ.val (deligneIn k W d))⁻¹).val j i = _
    rw [← map_inv, ← map_inv, hp, hq]

/-- Simultaneous conjugacy is preserved by the inverse-transpose automorphism. -/
def dualLClass : LClass k W n → LClass k W n :=
  Quotient.map dualL (by
    rintro φ ψ ⟨g,hg⟩
    refine ⟨GeneralLinear.inverseTranspose n ℂ g, fun t => ?_⟩
    exact (map_mul (GeneralLinear.inverseTranspose n ℂ) g (φ.val t)).symm.trans
      ((congrArg (GeneralLinear.inverseTranspose n ℂ) (hg t)).trans (map_mul _ _ _)))

private theorem scalar_continuous : Continuous (GeneralLinearGroup.scalar (Fin n) (R := ℂ)) := by
  have h : Continuous (Matrix.scalar (Fin n) (α := ℂ)) := by
    apply continuous_matrix
    intro i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.scalar_apply]
      exact continuous_id
    · simp [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hij]
      exact continuous_const
  exact Units.continuous_iff.mpr ⟨h.comp Units.continuous_val, h.comp Units.continuous_coe_inv⟩

variable (χ : W →ₜ* ℂˣ)

/-- Scalar twist through the Weil projection, with no boundedness condition. -/
def twistL (φ : LRep k W n) : LRep k W n := by
  let η := χ.toMonoidHom.comp (weilProj k W)
  have he (w : W) : lWeil (characterTwist φ.val η) w =
      GeneralLinearGroup.scalar _ (χ w) * lWeil φ.val w := by cases k <;> rfl
  refine ⟨characterTwist φ.val η, ?_, ?_, ?_⟩
  · intro w
    rw [he, Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      ← Matrix.smul_eq_diagonal_mul, map_smul]
    exact Module.End.IsSemisimple_smul _ (φ.property.1 w)
  · rw [funext he]
    exact (scalar_continuous.comp χ.continuous).mul φ.property.2.1
  · intro i j
    obtain ⟨p,hp⟩ := φ.property.2.2 i j
    refine ⟨p, fun d => ?_⟩
    have h : η (deligneIn k W d) = 1 := by cases k <;> exact map_one χ
    change (GeneralLinearGroup.scalar _ (η _) * φ.val _).val i j = _
    rw [h, map_one, one_mul, hp]

/-- Character twist on L-classes. -/
def twistLClass : LClass k W n → LClass k W n :=
  Quotient.map (twistL χ) (by
    rintro φ ψ ⟨g,hg⟩
    refine ⟨g, fun t => ?_⟩
    let z := χ (weilProj k W t)
    change g * (GeneralLinearGroup.scalar _ z * φ.val t) =
      GeneralLinearGroup.scalar _ z * ψ.val t * g
    rw [← mul_assoc, ← GeneralLinearGroup.scalar_commute z, mul_assoc, hg t, mul_assoc])

/-- The one-dimensional parameter attached to a continuous Weil character. -/
def characterL : LRep nonarchimedean W 1 :=
  twistL χ ⟨1, fun _ => by
    change Module.End.IsSemisimple (toLin' (1 : Matrix (Fin 1) (Fin 1) ℂ))
    rw [toLin'_one]
    exact Module.End.isSemisimple_id,
    continuous_const, fun i j => ⟨MvPolynomial.C ((1 : Matrix (Fin 1) (Fin 1) ℂ) i j),
      fun _ => (MvPolynomial.eval_C _).symm⟩⟩

def characterLClass : LClass nonarchimedean W 1 := lClassOf (characterL χ)

/-- The Weil character of the determinant. -/
def determinantLClass : LClass k W n → W →* ℂˣ :=
  Quotient.lift (fun φ => GeneralLinearGroup.det.comp (φ.val.comp (weilIn k W))) (by
    rintro φ ψ ⟨g,hg⟩
    apply MonoidHom.ext
    intro w
    have h := congrArg GeneralLinearGroup.det (hg (weilIn k W w))
    rw [map_mul, map_mul, mul_comm _ (GeneralLinearGroup.det g)] at h
    exact mul_left_cancel h)

/-- The full determinant factors through the Weil projection. -/
theorem determinantLClass_apply (φ : LRep nonarchimedean W n) (w : W) (d : SL₂) :
    determinantLClass (lClassOf φ) w = GeneralLinearGroup.det (φ.val (w,d)) := by
  let f := GeneralLinearGroup.det.comp (φ.val.comp (deligneIn nonarchimedean W))
  have hd : f d = 1 := by
    apply Abelianization.commutator_subset_ker f
    rw [Matrix.SL2.commutator_eq_top (a := (2 : ℂ)) (by norm_num) (by norm_num)]
    exact Subgroup.mem_top _
  have he : (w,d) = weilIn nonarchimedean W w * deligneIn nonarchimedean W d := by
    change (w,d) = (w, (1 : SL₂)) * (1,d)
    simp
  rw [he, map_mul, map_mul, show GeneralLinearGroup.det (φ.val (deligneIn nonarchimedean W d)) = 1 from hd, mul_one]
  rfl

end Langlands.Endoscopy.Parameter
