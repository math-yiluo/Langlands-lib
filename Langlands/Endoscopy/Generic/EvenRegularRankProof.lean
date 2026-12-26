import Langlands.Endoscopy.Generic.EvenRegularRank
import Langlands.Endoscopy.Generic.EvenLowerRankProof
import Langlands.Endoscopy.Generic.UnitaryRegularRankProof
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # Evaluation on a string of codimension one -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Module EvenOrthogonal NilpotentString
open scoped _root_.Matrix
namespace EvenRegularRank
variable {F : Type} [Field F] [CharZero F] {ι : Type} [Fintype ι] [DecidableEq ι]

omit [CharZero F] in
private theorem move_power {b X : Matrix ι ι F} (h : Xᵀ * b + b * X = 0) (k : ℕ) :
    (X ^ k)ᵀ * b = b * (-X) ^ k := by
  have hs : Xᵀ * b = b * -X := by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Matrix.transpose_mul, mul_assoc, hs, ← mul_assoc, ih, mul_assoc, pow_succ]

private theorem two_le {A : Matrix ι ι F} (ha : Aᵀ = -A) (hne : A ≠ 0) : 2 ≤ A.rank := by
  have hd (i : ι) : A i i = 0 := by
    have h : A i i = - A i i := Matrix.ext_iff.mpr ha i i
    exact (mul_eq_zero.mp ((two_mul _).trans (eq_neg_iff_add_eq_zero.mp h))).resolve_left two_ne_zero
  obtain ⟨i,j,hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! he
    exact hne (Matrix.ext he)
  let u (k : ι) : LinearMap.range A.mulVecLin := ⟨A *ᵥ Pi.single k 1, Pi.single k 1, rfl⟩
  have hu (r k : ι) : (u k).val r = A r k := by simp [u]
  have hi : LinearIndependent F ![u i, u j] := by
    rw [linearIndependent_fin2]
    constructor
    · change u j ≠ 0
      intro h
      apply hij
      rw [← hu, h]
      rfl
    · intro c h
      change c • u j = u i at h
      have hc := congrFun (congrArg Subtype.val h) j
      change c * (u j).val j = (u i).val j at hc
      rw [hu, hu, hd, mul_zero] at hc
      have hh : A j i = - A i j := Matrix.ext_iff.mpr ha i j
      exact hij (neg_eq_zero.mp (hh.symm.trans hc.symm))
  have hh := hi.fintype_card_le_finrank
  rw [Fintype.card_fin] at hh
  exact hh

private theorem zero_of_large_ker {b X : Matrix ι ι F} (hb : IsUnit b) (hs : bᵀ = b)
    (hx : Xᵀ * b + b * X = 0)
    (hk : Fintype.card ι ≤ finrank F (LinearMap.ker X.mulVecLin) + 1) : X = 0 := by
  by_contra hne
  have hn : b * X ≠ 0 := fun hz => hne (hb.mul_right_inj.mp (hz.trans (mul_zero b).symm))
  have ha : (b * X)ᵀ = -(b * X) := by
    rw [Matrix.transpose_mul, hs]
    exact eq_neg_of_add_eq_zero_left hx
  have h := (two_le ha hn).trans (Matrix.rank_mul_le_right b X)
  change 2 ≤ finrank F (LinearMap.range X.mulVecLin) at h
  have hr := X.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at hr
  omega

private theorem nil_bound {m : ℕ} {b X : Matrix ι ι F} (hc : Fintype.card ι = 2 * m + 2)
    (hb : IsUnit b) (hs : bᵀ = b) (hx : Xᵀ * b + b * X = 0) (hn : IsNilpotent X) :
    X ^ (2*m+1) = 0 := by
  have he := power hn
  rw [hc] at he
  by_contra hne
  obtain ⟨v,hv⟩ := chain he (by exact hne)
  have hi : LinearIndependent F (fun i : Fin (2*m+1) => X ^ i.val *ᵥ (X *ᵥ v)) := by
    have hl := hv.comp Fin.succ (Fin.succ_injective _)
    simpa only [Function.comp_def, Fin.val_succ, pow_succ, Matrix.mulVec_mulVec] using hl
  have hsk : (X ^ (2*m+1))ᵀ * b + b * X ^ (2*m+1) = 0 := by
    rw [move_power hx, Odd.neg_pow (show Odd (2*m+1) from ⟨m,rfl⟩), mul_neg, neg_add_cancel]
  have hk := ker_bound X (X ^ (2*m+1)) (X *ᵥ v) _ hi (Commute.refl X |>.pow_right _)
    (by rw [Matrix.mulVec_mulVec, ← pow_succ, he, Matrix.zero_mulVec])
  exact hne (zero_of_large_ker hb hs hsk (by omega))

private theorem orth {b X Y : Matrix ι ι F} (hs : bᵀ = b)
    (hx : Xᵀ * b + b * X = 0) (hy : Yᵀ * b + b * Y = 0) (hc : Commute X Y)
    (v : ι → F) (i : ℕ) : b.toBilin' (X ^ (2*i) *ᵥ v) (Y *ᵥ v) = 0 := by
  let A := (X ^ (2*i))ᵀ * b * Y
  have ha : Aᵀ = -A := by
    unfold A
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hs,
      ← mul_assoc, eq_neg_of_add_eq_zero_left hy, neg_mul, mul_assoc b,
      (hc.symm.pow_right _).eq, move_power hx, Even.neg_pow (even_two_mul i), mul_assoc]
  have hv := Matrix.dotProduct_transpose_mulVec A v v
  rw [ha, Matrix.neg_mulVec, dotProduct_neg] at hv
  have hz : v ⬝ᵥ A *ᵥ v = 0 :=
    (mul_eq_zero.mp ((two_mul _).trans (eq_neg_iff_add_eq_zero.mp hv.symm))).resolve_left two_ne_zero
  rw [Matrix.toBilin'_apply', Matrix.mulVec_mulVec, dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec,
    Matrix.mulVec_mulVec, ← mul_assoc]
  exact hz

private theorem upper {m : ℕ} {b : Matrix ι ι F} {V : Submodule F (Matrix ι ι F)}
    (hc : Fintype.card ι = 2 * m + 2) (hb : IsUnit b) (hs : bᵀ = b)
    (hV : ∀ y : V, y.valᵀ * b + b * y.val = 0) (x : V)
    (he : x.val ^ (2*m+1) = 0) (hne : x.val ^ (2*m) ≠ 0) :
    finrank F (LinearMap.ker ((LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp
      V.subtype)) ≤ m+1 := by
  obtain ⟨v,hv⟩ := chain he (by exact hne)
  let D := (LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp V.subtype
  let E := (NilpotentString.eval v).comp (V.subtype.comp D.ker.subtype)
  have comm (y : D.ker) : Commute x.val y.val.val := sub_eq_zero.mp (LinearMap.mem_ker.mp y.property)
  have hi : Function.Injective E := by
    intro y z hyz
    have hy : E (y - z) = 0 := (map_sub E y z).trans (sub_eq_zero.mpr hyz)
    have hk := ker_bound x.val (y - z).val.val v _ hv (comm (y - z)) hy
    apply sub_eq_zero.mp
    exact Subtype.ext (Subtype.ext (zero_of_large_ker hb hs (hV (y - z).val) (by omega)))
  let u := fun i : Fin (m+1) => x.val ^ (2*i.val) *ᵥ v
  have hu : LinearIndependent F u := by
    let f : Fin (m+1) → Fin (2*m+1) := fun i => ⟨2*i.val,by omega⟩
    have hf : Function.Injective f := by
      intro i j h
      have heq : 2 * i.val = 2 * j.val := congrArg Fin.val h
      exact Fin.ext (by omega)
    exact hv.comp f hf
  let W := Submodule.span F (Set.range u)
  have hsub : E.range ≤ b.toBilin'.orthogonal W := by
    rintro _ ⟨y,rfl⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i,rfl⟩ := hz
      exact orth hs (hV x) (hV y.val) (comm y) v i.val
    | zero => simp
    | add _ _ _ _ h k => simp [h,k]
    | smul _ _ _ h => simp [h]
  have hn := LinearMap.BilinForm.nondegenerate_toBilin'_of_det_ne_zero' b
    ((Matrix.isUnit_iff_isUnit_det b).mp hb).ne_zero
  have h := Submodule.finrank_mono hsub
  rw [LinearMap.finrank_range_of_inj hi, LinearMap.BilinForm.finrank_orthogonal hn,
    finrank_pi, hc, finrank_span_eq_card hu, Fintype.card_fin] at h
  change finrank F D.ker ≤ m + 1
  omega

end EvenRegularRank
open EvenRegularRank

theorem evenRegularRank : EvenRegularRankStatement := by
  intro F _ _ m d x hx
  have hc : Fintype.card (Index m) = 2 * m + 2 := by simp [Index,Half,two_mul]; omega
  have hb := EvenLowerRank.gram_unit m d
  have hs := EvenLowerRank.gram_symm m d
  have he := nil_bound hc hb hs (X := x.val) x.property hx
  refine ⟨he, ?_, ?_⟩
  · intro h hz
    exact (evenLowerRank F m d x hz).ne h
  intro hne
  have hu := upper hc hb hs (fun y : lieSpace m d => y.property) x he hne
  have hk := SplitLowerRank.large_kernel x.val.mulVecLin (2*m+1) (by rw [finrank_pi,hc]; omega)
    (by change Matrix.toLinAlgEquiv' x.val ^ (2*m+1) = 0; rw [← map_pow, he, map_zero])
  have hl := (skewRank (gram m d) (lieSpace m d) hb (.inl hs) (fun _ => Iff.rfl) x hx hk).1
  rw [hc] at hl
  have hr := ((LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp
    (lieSpace m d).subtype).finrank_range_add_finrank_ker
  rw [EvenLowerRank.dimension m d] at hr
  nlinarith

end Langlands.Endoscopy.Generic
