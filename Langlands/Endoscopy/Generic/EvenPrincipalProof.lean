import Langlands.Endoscopy.Generic.EvenPrincipal
import Langlands.Endoscopy.Generic.EvenChainProof
import Langlands.Endoscopy.Classical.EvenOrthogonalSource
import Langlands.GroupScheme.OrthogonalMatrix.Roots

/-! # The two fork coordinates of a rational chain -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open EvenOrthogonal EvenFrame GroupScheme.OrthogonalMatrix
open scoped _root_.Matrix
universe v
namespace EvenPrincipal
variable {K : Type v} [Field K] {m k : ℕ}

private abbrev e (i : Fin m) : Index m := .inl (some i)
private abbrev f (i : Fin m) : Index m := .inr (some i)
private abbrev p (m : ℕ) : Index m := .inl none
private abbrev q (m : ℕ) : Index m := .inr none

private def coeff (k : ℕ) (a b : K) : Simple (k+1) → K
  | .inl i => if i.val < k then 1 else a
  | .inr _ => b

private def simpleSum (k : ℕ) (a b : K) := ∑ j, coeff k a b j • negativeSimple K j

private theorem skew_sum (a b : K) (i j : Index (k+1)) :
    simpleSum k a b i j + simpleSum k a b j.swap i.swap = 0 := by
  simp only [simpleSum,Matrix.sum_apply,Matrix.smul_apply,← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun t _ => ?_
  rw [← smul_add]
  have h (x y : Index (k+1)) : x.swap = y.swap ↔ x = y := by cases x <;> cases y <;> simp
  simp only [negativeSimple,positiveSimple,Matrix.transpose_apply,Matrix.sub_apply,
    Matrix.single_apply,h,eq_swap_iff (x := rootRow t) (y := i),
    eq_swap_iff (x := rootCol t) (y := j)]
  simp only [and_comm,eq_comm (a := i),eq_comm (a := j),sub_add_sub_cancel,sub_self,smul_zero]

private theorem left_col (a b : K) (i : Index (k+1)) (j : Fin (k+1)) :
    simpleSum k a b i (e j) =
      coeff k a b (.inl j) * (if rootCol (.inl j) = i then 1 else 0) +
      (if Fin.last k = j ∧ q (k+1) = i then b else 0) := by
  let l : {j : Fin (k+1) // j.val + 1 = k+1} := ⟨Fin.last k,rfl⟩
  rw [simpleSum,Fintype.sum_sum_type,Matrix.add_apply,Matrix.sum_apply,Matrix.sum_apply,
    Finset.sum_eq_single_of_mem j (Finset.mem_univ _),
    Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
  · simp [negativeSimple,positiveSimple,Matrix.single_apply,e,rootRow,rootCol,l,coeff,q,and_comm]
  · intro x _ hx
    exact False.elim (hx (Subtype.ext (Fin.ext (show x.val.val = k by have := x.property; omega))))
  · intro x _ hx
    simp [negativeSimple,positiveSimple,e,rootRow,rootCol,hx]

private theorem outer (a b : K) (j : Fin (k+1)) (i : Index (k+1))
    (hi : ∀ t, i ≠ f t) : simpleSum k a b i (f j) = 0 := by
  rw [simpleSum,Matrix.sum_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  have h : Sum.inr (some (Sum.elim id Subtype.val t)) ≠ i := (hi _).symm
  simp [negativeSimple,positiveSimple,h,rootRow,f]

private theorem middle (a b : K) (i j : Index (k+1))
    (hi : i = p _ ∨ i = q _) (hj : j = p _ ∨ j = q _) : simpleSum k a b i j = 0 := by
  rw [simpleSum,Matrix.sum_apply]
  refine Finset.sum_eq_zero fun t _ => ?_
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    simp [negativeSimple,positiveSimple,rootRow,p,q]

private theorem cols (a b : K) (i : Index (k+1)) (j : Fin k) :
    simpleSum k a b i (e j.castSucc) = (Pi.single (e j.succ) (1 : K) : Space (k+1) K) i := by
  have hn : Fin.last k ≠ j.castSucc := (Fin.castSucc_ne_last j).symm
  have hr : rootCol (.inl j.castSucc) = e j.succ := by
    simp [rootCol,e,j.isLt]
    rfl
  rw [left_col,hr]
  simp [coeff,j.isLt,hn,Pi.single_apply,e,eq_comm]

private theorem last_col (a b : K) (i : Index (k+1)) :
    simpleSum k a b i (e (Fin.last k)) =
      (if i = p _ then a else 0) + (if i = q _ then b else 0) := by
  rw [left_col]
  simp [rootCol,coeff,p,eq_comm]

private theorem compare [CharZero K] (Z : Matrix (Index (k+1)) (Index (k+1)) K)
    (W : Space (k+1) K)
    (hs : ∀ i j, Z i j + Z j.swap i.swap = 0)
    (he : ∀ j, W (e j) = 0) (hf : ∀ j, W (f j) = 0)
    (ha : W (p _) ≠ 0) (hb : W (q _) ≠ 0)
    (hl : ∀ i (j : Fin k), Z i (e j.castSucc) =
      (Pi.single (e j.succ) (1 : K) : Space (k+1) K) i)
    (ht : ∀ i, Z i (e (Fin.last k)) = W i)
    (hr : ∀ i, (∀ t, i ≠ f t) → ∀ j, Z i (f j) = 0)
    (hw : (Z *ᵥ W) (p _) = 0 ∧ (Z *ᵥ W) (q _) = 0) :
    Z = simpleSum k (W (p _)) (W (q _)) := by
  let S := simpleSum k (W (p _)) (W (q _))
  have mirror (i j : Index (k+1)) (h : Z j.swap i.swap = S j.swap i.swap) :
      Z i j = S i j := by
    have h' := hs i j
    rw [h] at h'
    exact add_right_cancel (h'.trans (skew_sum _ _ _ _).symm)
  have L (i) (j : Fin (k+1)) : Z i (e j) = S i (e j) := by
    refine Fin.lastCases ?_ (fun l => ?_) j
    · unfold S
      rw [ht, last_col]
      rcases i with (_|i)|(_|i) <;> simp [p,q] <;> [exact he i; exact hf i]
    · exact (hl i l).trans (cols _ _ _ _).symm
  have R (i) (j : Fin (k+1)) : Z i (f j) = S i (f j) := by
    by_cases hi : ∀ t, i ≠ f t
    · exact (hr i hi j).trans (outer _ _ _ _ hi).symm
    · push Not at hi
      obtain ⟨t,rfl⟩ := hi
      exact mirror _ _ (L _ t)
  have off (i : Index (k+1)) : Z i i.swap = 0 := by
    have h := hs i i.swap
    rw [Sum.swap_swap, ← two_mul] at h
    exact (mul_eq_zero.mp h).resolve_left two_ne_zero
  have hpq : Z (p _) (q _) = 0 := off (p _)
  have hqp : Z (q _) (p _) = 0 := off (q _)
  have eval (i : Index (k+1)) :
      (Z *ᵥ W) i = Z i (p _) * W (p _) + Z i (q _) * W (q _) := by
    simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_option,
      show ∀ j, W (.inl (some j)) = 0 from he, show ∀ j, W (.inr (some j)) = 0 from hf,p,q]
  rw [eval,eval,hpq,hqp,zero_mul,zero_mul,add_zero,zero_add] at hw
  have hpp := (mul_eq_zero.mp hw.1).resolve_right ha
  have hqq := (mul_eq_zero.mp hw.2).resolve_right hb
  have M (i j : Index (k+1)) (hi : i = p _ ∨ i = q _) (hj : j = p _ ∨ j = q _) :
      Z i j = S i j := by
    refine Eq.trans ?_ (middle _ _ i j hi hj).symm
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> assumption
  ext i j
  change Z i j = S i j
  rcases j with (_|j)|(_|j)
  · rcases i with (_|i)|(_|i)
    · exact M _ _ (.inl rfl) (.inl rfl)
    · exact mirror _ _ (R _ i)
    · exact M _ _ (.inr rfl) (.inl rfl)
    · exact mirror _ _ (L _ i)
  · exact L _ j
  · rcases i with (_|i)|(_|i)
    · exact M _ _ (.inl rfl) (.inr rfl)
    · exact mirror _ _ (R _ i)
    · exact M _ _ (.inr rfl) (.inr rfl)
    · exact mirror _ _ (L _ i)
  · exact R _ j

variable {F : Type} [Field F] [Algebra F K] {d : Fˣ}

private theorem skew {C Z : Matrix (Index m) (Index m) K}
    {Y : Matrix (Index m) (Index m) F}
    (hc : IsUnit C) (hg : Cᵀ * polarMatrix (Half m) K * C = (gram m d).map (algebraMap F K))
    (hy : Yᵀ * gram m d + gram m d * Y = 0) (hz : Z * C = C * Y.map (algebraMap F K))
    (i j : Index m) : Z i j + Z j.swap i.swap = 0 := by
  let J := polarMatrix (Half m) K
  have ht : IsUnit Cᵀ := (Matrix.isUnit_transpose _).mpr hc
  have H : Zᵀ * J + J * Z = 0 := by
    apply ht.isRegular.left
    apply hc.isRegular.right
    have h := congrArg (fun A => Matrix.map A (algebraMap F K)) hy
    rw [Matrix.map_add _ (map_add _), Matrix.map_mul, Matrix.map_mul, ← hg,
      Matrix.transpose_map, Matrix.map_zero _ (map_zero _)] at h
    calc
      _ = (Z * C)ᵀ * J * C + Cᵀ * J * (Z * C) := by
        simp only [Matrix.transpose_mul, mul_add, add_mul, mul_assoc]
      _ = _ := by
        rw [hz]
        simp only [Matrix.transpose_mul,mul_assoc,J,mul_zero,zero_mul] at h ⊢
        exact h
  have h := congrFun (congrFun H i.swap) j
  rw [Matrix.add_apply, mul_polarMatrix_apply, polarMatrix_mul_apply, Matrix.transpose_apply,
    Matrix.zero_apply,Sum.swap_swap,add_comm] at h
  exact h

private def splitVec (r : K) (v : Space m F) : Space m K :=
  changeBasis m r *ᵥ (algebraMap F K ∘ v)

private theorem split_apply (r : K) (v : Space m F) :
    splitVec r v (p _) = algebraMap F K (v (p _)) + r * algebraMap F K (v (q _)) ∧
    splitVec r v (q _) = algebraMap F K (v (p _)) - r * algebraMap F K (v (q _)) ∧
    ∀ i, splitVec r v (e i) = algebraMap F K (v (e i)) ∧
      splitVec r v (f i) = algebraMap F K (v (f i)) := by
  simp [splitVec,Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_option,
    changeBasis,ite_mul,sub_eq_add_neg,p,q,e,f]

private theorem split_single (r : K) (i : Fin m) :
    splitVec r (left F i) = Pi.single (e i) 1 ∧
    splitVec r (right F i) = Pi.single (f i) 1 := by
  constructor <;> funext j <;> rcases j with (_|j)|(_|j) <;>
    simp [splitVec,Matrix.mulVec,dotProduct,changeBasis,left,right,e,f,Pi.single_apply]

private theorem split_smul (r : K) (v : Space m F) (c : F) :
    splitVec r (c • v) = algebraMap F K c • splitVec r v := by
  have h : algebraMap F K ∘ (c • v) = algebraMap F K c • (algebraMap F K ∘ v) := by
    funext i
    simp
  rw [splitVec,h,Matrix.mulVec_smul,splitVec]

private theorem fork (r : K) (hr : r ^ 2 = algebraMap F K d.val) (w : Space m F)
    (he : ∀ i, w (e i) = 0) (hww : form m d w w ≠ 0) :
    splitVec r w (p _) ≠ 0 ∧ splitVec r w (q _) ≠ 0 := by
  have h : 2 * (splitVec r w (p _) * splitVec r w (q _)) =
      algebraMap F K (form m d w w) := by
    rw [(split_apply r w).1,(split_apply r w).2.1]
    change _ = algebraMap F K (pairing m d w w)
    simp only [pairing,show ∀ i, w (.inl (some i)) = 0 from he,p,q,← hr,map_ofNat,
      zero_mul,mul_zero,zero_add,Finset.sum_const_zero,map_mul,map_sub]
    ring
  apply mul_ne_zero_iff.mp
  apply right_ne_zero_of_mul (a := (2 : K))
  rw [h]
  exact (map_ne_zero _).mpr hww

private theorem split_action {r : K} {Y : Matrix (Index m) (Index m) F}
    {Z : Matrix (Index m) (Index m) K}
    (hz : Z * changeBasis m r = changeBasis m r * Y.map (algebraMap F K))
    (v : Space m F) : Z *ᵥ splitVec r v = splitVec r (Y *ᵥ v) := by
  have h : algebraMap F K ∘ (Y *ᵥ v) = Y.map (algebraMap F K) *ᵥ (algebraMap F K ∘ v) :=
    funext ((algebraMap F K).map_mulVec Y v)
  rw [splitVec,Matrix.mulVec_mulVec,hz,splitVec,h,Matrix.mulVec_mulVec]

private theorem negative [CharZero F] (Y : Matrix (Index (k+1)) (Index (k+1)) F)
    (hy : Yᵀ * gram (k+1) d + gram (k+1) d * Y = 0)
    (w : Space (k+1) F) (he : ∀ i, w (e i) = 0) (hf : ∀ i, w (f i) = 0)
    (hww : form (k+1) d w w ≠ 0)
    (hl : ∀ i : Fin k, Y *ᵥ left F i.castSucc = left F i.succ)
    (ht : Y *ᵥ left F (Fin.last k) = w)
    (hw : Y *ᵥ w = -(form (k+1) d w w) • right F (Fin.last k))
    (hr : ∀ i : Fin k, Y *ᵥ right F i.succ = -right F i.castSucc)
    (hz : Y *ᵥ right F 0 = 0) : EvenNegative.{v} (k+1) d Y := by
  intro K _ _ _ r hs
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  obtain ⟨hc,hg,_⟩ := sourceStatement F (k+1) d K r hs
  let C := changeBasis (k+1) r
  let Z := C * Y.map (algebraMap F K) * C⁻¹
  let W := splitVec r w
  have hZ : Z * C = C * Y.map (algebraMap F K) :=
    Matrix.nonsing_inv_mul_cancel_right _ _ ((Matrix.isUnit_iff_isUnit_det _).mp hc)
  have act (v : Space (k+1) F) : Z *ᵥ splitVec r v = splitVec r (Y *ᵥ v) :=
    split_action hZ v
  obtain ⟨ha,hb⟩ := fork r hs w he hww
  refine ⟨coeff k (W (p _)) (W (q _)),?_,?_⟩
  · rintro (i|i)
    · simp only [coeff]
      split
      · exact one_ne_zero
      · exact ha
    · exact hb
  have we (i) : W (e i) = 0 := by
    unfold W
    rw [((split_apply r w).2.2 i).1,he,map_zero]
  have wf (i) : W (f i) = 0 := by
    unfold W
    rw [((split_apply r w).2.2 i).2,hf,map_zero]
  refine compare Z W (skew hc hg hy hZ) we wf ha hb ?_ ?_ ?_ ?_
  · intro i j
    have h := act (left F j.castSucc)
    rw [hl,(split_single r j.castSucc).1,(split_single r j.succ).1,
      Matrix.mulVec_single_one] at h
    exact congrFun h i
  · intro i
    have h := act (left F (Fin.last k))
    rw [ht,(split_single r (Fin.last k)).1,Matrix.mulVec_single_one] at h
    exact congrFun h i
  · intro i hi j
    refine Fin.cases ?_ (fun l => ?_) j
    · have h := act (right F 0)
      rw [hz,(split_single r 0).2,Matrix.mulVec_single_one] at h
      change Z.col (f 0) i = 0
      rw [h]
      simp [splitVec,Matrix.mulVec,dotProduct]
    · have h := act (right F l.succ)
      rw [hr,← neg_one_smul F,(split_single r l.succ).2,Matrix.mulVec_single_one,split_smul,
        (split_single r l.castSucc).2] at h
      change Z.col (f l.succ) i = 0
      rw [h]
      simp [hi]
  · have h := act w
    rw [hw,split_smul,(split_single r (Fin.last k)).2] at h
    unfold W
    rw [h]
    simp [p,q,f]

end EvenPrincipal

theorem evenPrincipal : EvenPrincipalStatement.{v} := by
  intro F _ _ m d x hx hreg
  cases m with
  | zero =>
    have h := (evenRegularRank F 0 d x hx).1
    simp only [mul_zero,zero_add,pow_one] at h
    refine ⟨1,?_⟩
    intro K _ _ _ r _
    exact ⟨fun _ => 1, fun _ => one_ne_zero, by simp [h,Simple]⟩
  | succ k =>
    obtain ⟨g,w,he,hf,hww,hl,ht,hw,hr,hz⟩ := evenChain k d x hx hreg
    let _ := evenAdjoint (k+1) d
    have hy := (g⁻¹ • x).property
    change (g⁻¹).val.val * x.val * ((g⁻¹).val⁻¹).val ∈ lieSpace (k+1) d at hy
    rw [Subgroup.coe_inv, inv_inv] at hy
    exact ⟨g, EvenPrincipal.negative _ hy w he hf hww hl ht hw hr hz⟩
end Langlands.Endoscopy.Generic
