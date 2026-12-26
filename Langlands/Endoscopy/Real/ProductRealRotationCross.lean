import Langlands.Endoscopy.Real.ProductRealRotationBlocks

/-! # Within-block and cross terms in the even orthogonal denominator -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

namespace SignBlock

variable {ι : Type*} [Fintype ι] (u : ι → ℤˣ)

private theorem split_pairs (f : ι → ι → ℂ) :
    (∏ i, ∏ j, f i j) =
    ((∏ i : Pos u, ∏ j : Pos u, f i j) * (∏ i : Neg u, ∏ j : Neg u, f i j)) *
      ∏ i : Pos u, ∏ j : Neg u, (f i j * f j i) := by
  let p := fun i => u i = 1
  have h (i : ι) := (Fintype.prod_subtype_mul_prod_subtype p (f i)).symm
  have ho := (Fintype.prod_subtype_mul_prod_subtype p (fun i => ∏ j, f i j)).symm
  rw [ho]
  simp only [h,Finset.prod_mul_distrib]
  rw [Finset.prod_comm (s := Finset.univ (α := Neg u)) (t := Finset.univ (α := Pos u))]
  ring

variable [LinearOrder ι]

/-- The even orthogonal denominator in an arbitrary finite ordering. -/
def delta (t : ι → ℂˣ) : ℂ :=
  ∏ i, ∏ j, if i < j then traceCoord (t j) - traceCoord (t i) else 1

/-- Sign of collecting positive indices before negative ones. -/
def shuffle : ℂ :=
  ∏ i : Pos u, ∏ j : Neg u, if i.val < j.val then (1 : ℂ) else -1

/-- Cross differences in positive block then negative block order. -/
def cross (t : ι → ℂˣ) : ℂ :=
  ∏ i : Pos u, ∏ j : Neg u, (traceCoord (t j) - traceCoord (t i))

theorem shuffle_sq : shuffle u * shuffle u = 1 := by
  simp only [shuffle,← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro i _
  apply Finset.prod_eq_one
  intro j _
  split <;> simp

theorem delta_blocks (t : ι → ℂˣ) :
    delta t = (delta (fun i : Pos u => t i) * delta (fun i : Neg u => t i)) *
      (shuffle u * cross u t) := by
  let f := fun i j => if i < j then traceCoord (t j) - traceCoord (t i) else (1 : ℂ)
  have he (i : Pos u) (j : Neg u) : f i j * f j i =
      (if i.val < j.val then (1 : ℂ) else -1) * (traceCoord (t j) - traceCoord (t i)) := by
    have hn : i.val ≠ j.val := fun h => j.property (h ▸ i.property)
    rcases lt_or_gt_of_ne hn with h|h
    · simp [f,h,not_lt.mpr h.le]
    · simp [f,h,not_lt.mpr h.le]
  refine (split_pairs u f).trans ?_
  rw [show (∏ i : Pos u, ∏ j : Neg u, (f i j * f j i)) = shuffle u * cross u t by
    simp only [he,shuffle,cross,Finset.prod_mul_distrib]]
  rfl

/-- The quotient of the unrestricted single-block parity alternant by its denominator. -/
def ratio (k : ι → ℕ) (t : ι → ℂˣ) (d : ℂ) : ℂ := alternant k t d / delta t

/-- The two products for the parity `d`, now with their own denominators. -/
def ratioSum (k : ι → ℕ) (t : ι → ℂˣ) (d : ℂ) : ℂ :=
  let L := ratio (fun i : Pos u => k i) (fun i : Pos u => t i)
  let R := ratio (fun i : Neg u => k i) (fun i : Neg u => t i)
  L 1 * R d + L (-1) * R (-d)

theorem blockSum_div_delta (k : ι → ℕ) (t : ι → ℂˣ) (d : ℂ) :
    blockSum u k t d / delta t = shuffle u * ratioSum u k t d / cross u t := by
  rw [delta_blocks u,div_mul_eq_div_div,div_mul_eq_div_div]
  have hs : (shuffle u)⁻¹ = shuffle u := by
    rcases mul_self_eq_one_iff.mp (shuffle_sq u) with h|h <;> simp [h]
  have hr : blockSum u k t d / (delta (fun i : Pos u => t i) * delta (fun i : Neg u => t i)) =
      ratioSum u k t d := by
    unfold blockSum ratioSum ratio
    simp only [add_div,div_mul_div_comm]
    congr 6
  rw [hr,div_eq_mul_inv (ratioSum _ _ _ _),hs,mul_comm (ratioSum _ _ _ _)]

end SignBlock

variable {s : Shape} {m : ℕ} {k : s.I → ℕ}

theorem delta_eq_denominator (he : s.NO % 2 = 0) (t : Coordinates s) :
    SignBlock.delta t = denominator t := by
  simp only [denominator,he,pow_zero,Finset.prod_const_one,one_mul,Matrix.det_vandermonde,
    SignBlock.delta,Function.comp_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_filter,show Finset.univ.filter (fun j => i < j) = Finset.Ioi i by ext; simp]

theorem delta_permute (he : s.NO % 2 = 0) (p : Equiv.Perm (Index s)) (t : Coordinates s) :
    SignBlock.delta (t ∘ p) = ((p.sign : ℤ) : ℂ) * denominator t := by
  rw [delta_eq_denominator (s := s) he,show t ∘ p = act (s := s) (p,fun _ => false) t from rfl,
    denominator_act,orientation,he,pow_zero,one_mul]

theorem block_denominators_ne (he : s.NO % 2 = 0) (p : Equiv.Perm (Index s))
    (u : Index s → ℤˣ) {t : Coordinates s} (ht : denominator t ≠ 0) :
    SignBlock.delta (fun i : SignBlock.Pos u => t (p i)) ≠ 0 ∧
    SignBlock.delta (fun i : SignBlock.Neg u => t (p i)) ≠ 0 ∧
    SignBlock.cross u (t ∘ p) ≠ 0 := by
  have h : SignBlock.delta (t ∘ p) ≠ 0 := by
    rw [delta_permute he]
    exact mul_ne_zero (by exact_mod_cast p.sign.ne_zero) ht
  rw [SignBlock.delta_blocks u,ne_eq,mul_eq_zero,mul_eq_zero,mul_eq_zero] at h
  simp only [not_or] at h
  exact ⟨h.1.1,h.1.2,h.2.2⟩

theorem Chamber.placedBlocks_div (C : Chamber s k) (hn : s.NO = 2 * (m + 1)) (a : Move s)
    (u : PairSigns m) (p : Equiv.Perm (Index s)) (t : Coordinates s) :
    C.placedBlocks hn a u p t / denominator t =
    SignBlock.shuffle (chamberSigns hn u) *
      SignBlock.ratioSum (chamberSigns hn u) C.weight (t ∘ p) (flips a) /
        SignBlock.cross (chamberSigns hn u) (t ∘ p) := by
  have he : s.NO % 2 = 0 := by omega
  have hd := delta_permute he p t
  rw [← SignBlock.blockSum_div_delta,hd,placedBlocks]
  have hs : (((p.sign : ℤ) : ℂ))⁻¹ = ((p.sign : ℤ) : ℂ) := by
    rcases Int.units_eq_one_or p.sign with hp|hp <;> norm_num [hp]
  rw [div_mul_eq_div_div,div_eq_mul_inv (SignBlock.blockSum _ _ _ _),hs,mul_comm]

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
