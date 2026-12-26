import Langlands.Endoscopy.Real.ProductRealRotationFibre

/-! # A determinant projection for the sign fibre of a type D alternant -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

namespace SignBlock

variable {ι : Type*} (u v : ι → ℤˣ) (k : ι → ℕ) (t : ι → ℂˣ)

/-- Row `i` is a coordinate and column `j` is a weight. An inversion has coefficient `c`. -/
def powers (c : ℂ) : Matrix ι ι ℂ := Matrix.of fun i j =>
  (t i : ℂ) ^ k j + c * ((t i)⁻¹ : ℂˣ).val ^ k j

/-- Only entries matching the two signs can contribute to a determinant term. -/
def matched (c : ℂ) : Matrix ι ι ℂ := Matrix.of fun i j =>
  if v i = u j then powers k t c i j else 0

variable [Fintype ι] [DecidableEq ι]

def flipProduct (c : ℂ) (e : ι → Bool) : ℂ := ∏ j, if e j then c else 1

omit [DecidableEq ι] in
theorem flipProduct_sign (e : ι → Bool) :
    flipProduct (-1) e = 1 ∨ flipProduct (-1) e = -1 := by
  apply mul_self_eq_one_iff.mp
  rw [flipProduct,← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro j _
  split <;> simp

def signedTerm (b : Equiv.Perm ι × (ι → Bool)) : ℂ :=
  ((b.1.sign : ℤ) : ℂ) * ∏ j, ((if b.2 j then (t (b.1 j))⁻¹ else t (b.1 j) : ℂˣ) : ℂ) ^ k j

private theorem powers_prod (c : ℂ) (p : Equiv.Perm ι) :
    (∏ j, powers k t c (p j) j) =
      ∑ e : ι → Bool, flipProduct c e *
        ∏ j, ((if e j then (t (p j))⁻¹ else t (p j) : ℂˣ) : ℂ) ^ k j := by
  simp only [flipProduct,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : ι => Bool) (fun j e =>
    (if e then c else 1) * ((if e then (t (p j))⁻¹ else t (p j) : ℂˣ) : ℂ) ^ k j)]
  apply Finset.prod_congr rfl
  intro j _
  simp [powers,add_comm]

/-- Expansion by permutations and independent choices of inverted coordinates. -/
theorem det_matched (c : ℂ) :
    (matched u v k t c).det = ∑ b : Equiv.Perm ι × (ι → Bool),
      if v ∘ b.1 = u then flipProduct c b.2 * signedTerm k t b else 0 := by
  rw [Matrix.det_apply',Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  by_cases h : v ∘ p = u
  · subst u
    simp only [matched,Matrix.of_apply,Function.comp_apply,ite_true,powers_prod,Finset.mul_sum,
      signedTerm]
    exact Finset.sum_congr rfl fun e _ => mul_left_comm _ _ _
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have hz : matched u v k t c (p i) i = 0 := ite_eq_right hi
    rw [Finset.prod_eq_zero (f := fun j => matched u v k t c (p j) j)
      (Finset.mem_univ i) hz,mul_zero]
    simp [h]

/-- Projection to flip product `d` when `d` is a sign. -/
def parityDet (d : ℂ) : ℂ :=
  ((matched u v k t 1).det + d * (matched u v k t (-1)).det) / 2

theorem parityDet_sum (d : ℂ) (hd : d = 1 ∨ d = -1) :
    parityDet u v k t d = ∑ b : Equiv.Perm ι × (ι → Bool),
      if d = flipProduct (-1) b.2 then
        (if v ∘ b.1 = u then signedTerm k t b else 0) else 0 := by
  simp only [parityDet,det_matched,Finset.mul_sum,← Finset.sum_add_distrib,Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  have ho : flipProduct 1 b.2 = 1 := by simp [flipProduct]
  by_cases h : v ∘ b.1 = u
  · rcases hd with rfl|rfl <;> rcases flipProduct_sign b.2 with he|he <;>
      norm_num [h,ho,he]
  · simp [h]

/-- A single block, with no condition on which coordinates can carry which weights. -/
def alternant (d : ℂ) : ℂ := ((powers k t 1).det + d * (powers k t (-1)).det) / 2

theorem alternant_sum (d : ℂ) (hd : d = 1 ∨ d = -1) :
    alternant k t d = ∑ b : Equiv.Perm ι × (ι → Bool) with d = flipProduct (-1) b.2,
      signedTerm k t b := by
  have hm (c : ℂ) : matched 1 1 k t c = powers k t c := by ext; simp [matched]
  simpa [parityDet,hm,alternant,Finset.sum_filter,show ∀ p : Equiv.Perm ι,
    (1 : ι → ℤˣ) ∘ p = 1 from fun _ => rfl] using parityDet_sum 1 1 k t d hd

end SignBlock

open TorusCocycle
variable {s : Shape} {m : ℕ} {k : s.I → ℕ}

/-- A list of plane signs indexed in the order of the chamber. -/
def chamberSigns (hn : s.NO = 2 * (m + 1)) (u : PairSigns m) : Index s → ℤˣ :=
  u ∘ (chamberOrder hn).symm

theorem chamberSigns_comp_iff (hn : s.NO = 2 * (m + 1)) (b : Move s) (u v : PairSigns m) :
    chamberSigns hn v ∘ b.1 = chamberSigns hn u ↔ pushSigns hn b u = v := by
  rw [pushSigns_eq_iff]
  constructor
  · intro h
    funext i
    simpa [chamberSigns,planeSigns,planeOrder] using congrFun h (chamberOrder hn i)
  · rintro rfl
    funext i
    simp [chamberSigns,planeSigns,planeOrder]

theorem Chamber.signFibre_eq_parityDet (C : Chamber s k) (hn : s.NO = 2 * (m + 1))
    (a : Move s) (u v : PairSigns m) (t : Coordinates s) :
    C.signFibre hn a u v t = SignBlock.parityDet (chamberSigns hn u) (chamberSigns hn v)
      C.weight t (flips a) := by
  rw [SignBlock.parityDet_sum _ _ _ _ _ (flips_sign a),signFibre,Finset.sum_filter]
  let f (b : Move s) := if pushSigns hn b u = v then SignBlock.signedTerm C.weight t b else 0
  let S := Finset.univ.filter (fun b : Move s => flips a = flips b)
  have he := Finset.sum_subtype (F := inferInstanceAs (Fintype (ParityMoves a)))
    (p := fun b : Move s => flips a = flips b) S (by simp [S]) f
  refine he.symm.trans ?_
  unfold S
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro b _
  simp only [chamberSigns_comp_iff hn b u v,f,flips,SignBlock.flipProduct]
  congr 1

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
