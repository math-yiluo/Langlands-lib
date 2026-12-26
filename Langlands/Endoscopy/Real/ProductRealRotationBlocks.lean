import Langlands.Endoscopy.Real.ProductRealRotationDeterminant

/-! # Factorization of a marked alternant into the two sign blocks -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

namespace SignBlock
variable {ι : Type*} (u : ι → ℤˣ) (k : ι → ℕ) (t : ι → ℂˣ)

abbrev Pos := {j // u j = 1}
abbrev Neg := {j // u j ≠ 1}

private theorem matched_blocks (c : ℂ) :
    let e := Equiv.sumCompl (fun i => u i = 1)
    (matched u u k t c).submatrix e e = Matrix.fromBlocks
      (powers (fun i : Pos u => k i) (fun i : Pos u => t i) c) 0 0
      (powers (fun i : Neg u => k i) (fun i : Neg u => t i) c) := by
  intro e
  ext (i|i) (j|j)
  · exact ite_eq_left (i.property.trans j.property.symm)
  · exact ite_eq_right (fun h => j.property (h.symm.trans i.property))
  · exact ite_eq_right (fun h => i.property (h.trans j.property))
  · exact ite_eq_left ((Int.units_ne_iff_eq_neg.mp i.property).trans
      (Int.units_ne_iff_eq_neg.mp j.property).symm)

variable [Fintype ι] [DecidableEq ι]

theorem det_matched_self (c : ℂ) :
    (matched u u k t c).det =
      (powers (fun i : Pos u => k i) (fun i : Pos u => t i) c).det *
      (powers (fun i : Neg u => k i) (fun i : Neg u => t i) c).det := by
  rw [← Matrix.det_submatrix_equiv_self (Equiv.sumCompl (fun i => u i = 1)),
    matched_blocks,Matrix.det_fromBlocks_zero₂₁]

variable {u} {v : ι → ℤˣ}

theorem det_matched_permute (p : Equiv.Perm ι) (h : v ∘ p = u) (c : ℂ) :
    (matched u v k t c).det = ((p.sign : ℤ) : ℂ) * (matched u u k (t ∘ p) c).det := by
  have he : (matched u v k t c).submatrix p id = matched u u k (t ∘ p) c := by
    ext i j
    have hp : v (p i) = u i := congrFun h i
    simp only [matched,powers,Matrix.submatrix_apply,Matrix.of_apply,Function.comp_apply,id_eq,hp]
  rw [← he,Matrix.det_permute,← mul_assoc]
  have hs : ((p.sign : ℤ) : ℂ) * ((p.sign : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or p.sign with hp|hp <;> norm_num [hp]
  rw [hs,one_mul]

variable (u)

/-- Use both ways of distributing total flip parity `d` between the two blocks. -/
def blockSum (d : ℂ) : ℂ :=
  let L := alternant (fun i : Pos u => k i) (fun i : Pos u => t i)
  let R := alternant (fun i : Neg u => k i) (fun i : Neg u => t i)
  L 1 * R d + L (-1) * R (-d)

theorem parityDet_blocks (p : Equiv.Perm ι) (h : v ∘ p = u) (d : ℂ) :
    parityDet u v k t d = ((p.sign : ℤ) : ℂ) * blockSum u k (t ∘ p) d := by
  rw [parityDet,det_matched_permute k t p h,det_matched_permute k t p h,
    det_matched_self,det_matched_self]
  unfold blockSum alternant
  ring

end SignBlock

open EllipticPlanes TorusCocycle
variable {s : Shape} {m : ℕ} {k : s.I → ℕ} (hn : s.NO = 2 * (m + 1))

/-- The sum of the two products of block alternants with the sign of the reordering. -/
def Chamber.placedBlocks (C : Chamber s k) (hn : s.NO = 2 * (m + 1)) (a : Move s)
    (u : PairSigns m) (p : Equiv.Perm (Index s)) (t : Coordinates s) : ℂ :=
  ((p.sign : ℤ) : ℂ) * SignBlock.blockSum (chamberSigns hn u) C.weight (t ∘ p) (flips a)

theorem Chamber.signFibre_blocks (C : Chamber s k) (a : Move s) (u v : PairSigns m)
    (p : Equiv.Perm (Index s)) (hp : chamberSigns hn v ∘ p = chamberSigns hn u)
    (t : Coordinates s) : C.signFibre hn a u v t = C.placedBlocks hn a u p t := by
  rw [C.signFibre_eq_parityDet,SignBlock.parityDet_blocks _ _ _ p hp]
  rfl

/-- Choose a permutation for each assignment of the weight signs to the coordinates. -/
theorem exists_matching_permutations (u : PairSigns m) :
    ∃ p : RotationSigns u → Equiv.Perm (Index s),
      ∀ v, chamberSigns hn v.val ∘ p v = chamberSigns hn u := by
  have he (v : RotationSigns u) : ∃ p : Equiv.Perm (Index s),
      chamberSigns hn v.val ∘ p = chamberSigns hn u := by
    obtain ⟨p,hp⟩ := exists_planeOrder hn v.property.symm
    exact ⟨p,(chamberSigns_comp_iff hn (p,fun _ => false) u v.val).mpr
      ((pushSigns_eq_iff _ _ _ _).mpr hp)⟩
  choose p hp using he
  exact ⟨p,hp⟩

theorem Chamber.markedAlternant_blocks (C : Chamber s k) (a : Move s) (u : PairSigns m)
    (p : RotationSigns u → Equiv.Perm (Index s))
    (hp : ∀ v, chamberSigns hn v.val ∘ p v = chamberSigns hn u)
    {z : PairSigns m} (r : RotationSigns z) (t : Coordinates s) :
    C.markedAlternant hn a (fun y => (rotationLabel y (toRotationDual m u) : ℂ)) r t =
      ∑ v : RotationSigns u, ((signLabel m r.val v.val / signLabel m z u : ℂˣ) : ℂ) *
        C.placedBlocks hn a u (p v) t := by
  rw [C.markedAlternant_representatives]
  let f (v : PairSigns m) := ((signLabel m r.val v / signLabel m z u : ℂˣ) : ℂ) *
    C.signFibre hn a u v t
  let S := Finset.univ.filter (fun v : PairSigns m => positivePlanes v = positivePlanes u)
  have he := Finset.sum_subtype (F := inferInstanceAs (Fintype (RotationSigns u)))
    (p := fun v : PairSigns m => positivePlanes v = positivePlanes u) S (by simp [S]) f
  have hs : ∑ v, f v = ∑ v ∈ S, f v := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro v hv hvs
    have hn' : positivePlanes u ≠ positivePlanes v := fun h => hvs (Finset.mem_filter.mpr ⟨hv,h.symm⟩)
    unfold f
    rw [C.signFibre_zero hn a u v t hn',mul_zero]
  refine hs.trans (he.trans (Finset.sum_congr rfl ?_))
  intro v _
  unfold f
  rw [C.signFibre_blocks hn a u v.val (p v) (hp v)]

end Langlands.Endoscopy.Real.ProductGlobalization.Cartan
