import Langlands.Endoscopy.Parameter.ArthurTwist
import Langlands.Endoscopy.Parameter.HyperbolicPairProof
import Langlands.Endoscopy.Classification.StandardDegree
import Langlands.Representation.IrreducibleLine

/-! # Hyperbolic planes containing prescribed Weil characters -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Parameter Parameter.LocalKind Parameter.HyperbolicPair _root_.Matrix
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
universe u
variable {W : Type u} [Group W] [TopologicalSpace W]

namespace CharacterPlane

private def trivialLine (W : Type u) [Group W] [TopologicalSpace W] : ARep nonarchimedean W 1 := by
  let ψ : AHom nonarchimedean W 1 := 1
  have he : aWeil ψ = fun _ => 1 := rfl
  refine ⟨ψ,⟨?_,?_,?_⟩,?_⟩
  · rw [he]
    intro w
    rw [Units.val_one, toLin'_one]
    exact Module.End.isSemisimple_id
  · rw [he]
    exact continuous_const
  · intro i j
    exact ⟨MvPolynomial.C ((1 : Matrix (Fin 1) (Fin 1) ℂ) i j),
      fun _ _ => by rw [MvPolynomial.eval_C]; rfl⟩
  · rw [he,BoundedOnWeil,Set.range_const,closure_singleton]
    exact isCompact_singleton

variable (D : ConjugationData W) (hd : Continuous D.c)
    (χ : W →ₜ* ℂˣ) (hc : IsCompact (closure (Set.range χ)))

/-- The character as a one-dimensional Arthur parameter. -/
def line : ARep nonarchimedean W 1 := twistA χ hc (trivialLine W)

theorem simple : (matrixObject (line χ hc).val).IsIrreducible := by
  apply Representation.isIrreducible_of_complex_finrank_eq_one
  change Module.finrank ℂ (Fin 1 → ℂ) = 1
  simp

theorem entry (w : W) (d a : SL₂) :
    ((line χ hc).val ((w,d),a)).val 0 0 = (χ w : ℂ) := by
  change (GeneralLinearGroup.scalar (Fin 1) (χ w) * 1).val 0 0 = _
  rw [mul_one,GeneralLinearGroup.coe_scalar,Matrix.scalar_apply,diagonal_apply_eq]

/-- The second character is dual to the conjugate of the first. -/
def partner : W →ₜ* ℂˣ where
  toMonoidHom := (χ.toMonoidHom.comp D.c.toMonoidHom)⁻¹
  continuous_toFun := (χ.continuous.comp hd).inv

include hc in
theorem bounded : IsCompact (closure (Set.range (partner D hd χ))) := by
  apply (hc.image continuous_inv).closure_of_subset
  rintro _ ⟨w,rfl⟩
  exact ⟨χ (D.c w),subset_closure ⟨_,rfl⟩,rfl⟩

/-- Direct sum of a character and its conjugate dual. -/
def plane : ARep nonarchimedean W 2 :=
  sumRep (line χ hc) (line (partner D hd χ) (bounded D hd χ hc))

theorem matrix (w : W) (d a : SL₂) :
    ((plane D hd χ hc).val ((w,d),a)).val = !![(χ w : ℂ),0;0,((χ (D.c w))⁻¹ : ℂˣ).val] := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact entry χ hc w d a
  · rfl
  · rfl
  · exact entry (partner D hd χ) (bounded D hd χ hc) w d a

theorem parity : HasParity ((D.prodTrivial SL₂).prodTrivial SL₂) (plane D hd χ hc).val (-1) := by
  apply (parityMatrix _ _ _ _ _).mpr
  let A := !![(0 : ℂ),(χ D.d : ℂ);-1,0]
  have ha : A.det ≠ 0 := by simp [A,det_fin_two]
  refine ⟨.inr rfl,GeneralLinearGroup.mkOfDetNeZero A ha,?_,?_⟩
  · rintro ⟨⟨w,d⟩,a⟩
    change ((plane D hd χ hc).val ((D.c w,d),a)).valᵀ * A *
      ((plane D hd χ hc).val ((w,d),a)).val = A
    have h : χ (D.c (D.c w)) = χ w := by
      rw [D.twice,map_mul,map_mul,map_inv,mul_comm _ (χ w),mul_assoc,inv_mul_cancel,mul_one]
    rw [matrix,matrix,h]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A,Matrix.mul_apply,Fin.sum_univ_two,Units.val_inv_eq_inv_val,mul_assoc]
    rw [mul_left_comm,mul_inv_cancel₀ (Units.ne_zero _),mul_one]
  · change Aᵀ = (-1 : ℂ) • (A * ((plane D hd χ hc).val ((D.d,1),1)).val)
    rw [matrix,D.fixed]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]

theorem ordinary : ForOddSO 1 (plane (.untwisted W) continuous_id χ hc).val := by
  refine ⟨parity (.untwisted W) continuous_id χ hc,?_⟩
  apply MonoidHom.ext
  rintro ⟨⟨w,d⟩,a⟩
  apply Units.ext
  change ((plane (.untwisted W) continuous_id χ hc).val ((w,d),a)).val.det = 1
  rw [matrix (.untwisted W) continuous_id χ hc w d a,det_fin_two]
  simp [ConjugationData.untwisted]

variable [IsTopologicalGroup W] (q : Quadratic W)

def lift : ConjugationData q.val.ker :=
  ConjugationData.ofLift q.val.ker q.property.2.1.choose (by
    change q.val (_ ^ 2) = 1
    rw [map_pow,q.property.2.2])

theorem continuous_lift : Continuous (lift q).c := by
  apply continuous_induced_rng.mpr
  simp only [Function.comp_def,lift,ConjugationData.ofLift,MulAut.conjNormal_symm_apply]
  fun_prop

theorem unitary (η : q.val.ker →ₜ* ℂˣ) (hη : IsCompact (closure (Set.range η))) :
    ForUnitary (quadraticAction q) 2 (plane (lift q) (continuous_lift q) η hη).val := by
  unfold ForUnitary
  norm_num
  exact parity (lift q) (continuous_lift q) η hη

end CharacterPlane
end Langlands.Endoscopy.Classification
