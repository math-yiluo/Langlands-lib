import Langlands.Endoscopy.Generic.EvenChain
import Langlands.Endoscopy.Generic.EvenRegularRankProof
import Langlands.Endoscopy.Generic.RegularStringProof
import Langlands.Endoscopy.Generic.EvenFrameProof

/-! # Pairing the outer parts of a regular string -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open EvenOrthogonal EvenFrame EpsilonHermitianForm
open scoped _root_.Matrix
namespace EvenChain
variable {F : Type} [Field F] [CharZero F] {m : ℕ} {d : Fˣ}

private theorem string (hm : 0 < m) (x : lieSpace m d) (hx : IsNilpotent x.val)
    (hn : x.val ^ (2*m) ≠ 0) :
    ∃ (v : ℕ → Space m F) (c : F), c ≠ 0 ∧
      (∀ i, x.val *ᵥ v i = v (i+1)) ∧ v (2*m+1) = 0 ∧
      ∀ i j, form m d (v i) (v j) = if i+j = 2*m then (-1)^i * c else 0 := by
  let b := gram m d
  let σ := (Matrix.transposeLinearEquiv (Index m) (Index m) F F).toLinearMap
  let tr := Matrix.traceLinearMap (Index m) F F
  have htr (a : Matrix (Index m) (Index m) F)
      (h : ∀ c : Matrix (Index m) (Index m) F, tr (a * c) = 0) : a = 0 := by
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro c
    rw [zero_mul, Matrix.trace_zero]
    exact h c
  have hb := EvenLowerRank.gram_unit m d
  obtain ⟨H,L,hH,_,_,h₁,h₂,h₃⟩ := skewTriple b σ tr hb Matrix.transpose_mul
    Matrix.transpose_transpose (.inl (EvenLowerRank.gram_symm m d)) Matrix.trace_mul_comm
    (fun _ u => (Matrix.isNilpotent_trace_of_isNilpotent u).eq_zero) htr x.val hx x.property
  have he := (evenRegularRank F m d x hx).1
  obtain ⟨v,c,hc,h⟩ := regularString (RingHom.id F) b x.val H L (2*m)
    (.inr ⟨by omega,by simp [Index,Half,two_mul]; omega⟩) hb x.property hH he hn h₁ h₂ h₃
  refine ⟨fun i => x.val ^ i *ᵥ v,c,hc,fun i => ?_,?_,fun i j => ?_⟩
  · rw [Matrix.mulVec_mulVec, ← pow_succ']
  · simp only [he,Matrix.zero_mulVec]
  · rw [← MatrixModel.Comparison.gram_eval]
    exact h i j

private theorem frame (d : Fˣ) (v : ℕ → Space m F) (c : F) (hc : c ≠ 0)
    (h : ∀ i j, form m d (v i) (v j) = if i+j = 2*m then (-1)^i * c else 0) :
    ∃ g : evenPoints m d, (∀ i, g.val.val *ᵥ left F i = v i.val) ∧
      ∀ i, g.val.val *ᵥ right F i = ((-1)^i.val * c)⁻¹ • v (2*m-i.val) := by
  apply evenFrame m d (fun i => v i.val) (fun i => ((-1)^i.val * c)⁻¹ • v (2*m-i.val))
  · intro i j
    rw [h,ite_eq_right (by omega)]
  · intro i j
    rw [map_smul_left,map_smul_right,h,ite_eq_right (by omega),zero_mul,mul_zero]
  · intro i j
    rw [map_smul_right,RingInvo.conj_id_apply,h]
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left (by omega),mul_inv_cancel₀ (mul_ne_zero (by simp) hc),ite_eq_left rfl]
    · rw [ite_eq_right (show i.val + (2*m-j.val) ≠ 2*m by omega),zero_mul,ite_eq_right hij]

omit [CharZero F] in
private theorem isometry (g : evenPoints m d) (x y : Space m F) :
    form m d (g.val.val *ᵥ x) (g.val.val *ᵥ y) = form m d x y := by
  rw [← MatrixModel.Comparison.gram_eval,← MatrixModel.Comparison.pull_eval,g.property.1,
    MatrixModel.Comparison.gram_eval]

end EvenChain
open EvenChain

theorem evenChain : EvenChainStatement := by
  intro F _ _ k d x hx hn
  obtain ⟨v,c,hc,hxv,hz,h⟩ := string (Nat.succ_pos k) x hx hn
  obtain ⟨g,he,hf⟩ := frame d v c hc h
  let w := (g.val⁻¹).val *ᵥ v (k+1)
  have hw : g.val.val *ᵥ w = v (k+1) := by
    unfold w
    rw [Matrix.mulVec_mulVec,Units.mul_inv,Matrix.one_mulVec]
  have hb : form (k+1) d w w = (-1)^(k+1) * c := by
    rw [← isometry g,hw,h,ite_eq_left (by omega)]
  let Y := (g.val⁻¹).val * x.val * g.val.val
  have hy (z : Space (k+1) F) : g.val.val *ᵥ (Y *ᵥ z) = x.val *ᵥ (g.val.val *ᵥ z) := by
    unfold Y
    rw [Matrix.mulVec_mulVec, ← mul_assoc, ← mul_assoc,Units.mul_inv,one_mul,Matrix.mulVec_mulVec]
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr g.val.isUnit
  refine ⟨g,w,fun i => ?_,fun i => ?_,?_,fun i => ?_,?_,?_,fun i => ?_,?_⟩
  · rw [← col_right d w i,← isometry g,hw,hf,map_smul_right,h,ite_eq_right (by omega),zero_mul]
  · rw [← col_left d w i,← isometry g,hw,he,h,ite_eq_right (by omega)]
  · rw [hb]
    exact mul_ne_zero (by simp) hc
  · change Y *ᵥ left F i.castSucc = left F i.succ
    apply hi
    rw [hy,he,hxv,he]
    rfl
  · change Y *ᵥ left F (Fin.last k) = w
    apply hi
    rw [hy,he,hxv,hw]
    rfl
  · change Y *ᵥ w = _ • right F (Fin.last k)
    apply hi
    rw [hy,hw,hxv,hb,Matrix.mulVec_smul,hf,smul_smul,Fin.val_last,pow_succ]
    rw [show -((-1 : F)^k * -1 * c) = (-1)^k * c by ring,
      mul_inv_cancel₀ (mul_ne_zero (by simp) hc),one_smul,show 2*(k+1)-k = k+1+1 by omega]
  · change Y *ᵥ right F i.succ = -right F i.castSucc
    apply hi
    rw [hy,hf,Matrix.mulVec_smul,hxv,Matrix.mulVec_neg,hf,Fin.val_succ,Fin.val_castSucc,
      show 2*(k+1)-(i.val+1)+1 = 2*(k+1)-i.val by omega,pow_succ]
    simp
  · change Y *ᵥ right F 0 = 0
    apply hi
    rw [hy,hf,Matrix.mulVec_smul,hxv,Fin.val_zero,Nat.sub_zero,hz,smul_zero,Matrix.mulVec_zero]

end Langlands.Endoscopy.Generic
