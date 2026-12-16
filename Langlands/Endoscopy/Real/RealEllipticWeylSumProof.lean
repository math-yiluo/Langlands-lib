import Langlands.Endoscopy.Real.RealEllipticWeylSumStatement
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Fintype

/-! # The sign orbit in the real elliptic Weyl sum -/

namespace Langlands.Endoscopy.Real

open EvenOrthogonal EllipticPlanes

namespace EllipticSum

variable {m : ℕ}

/-- The distinguished plane contributes separately to the signature. -/
theorem positivePlanes_eq (t : PairSigns m) :
    positivePlanes t = (if t none = 1 then 1 else 0) + positive t := by
  simpa [Half, positivePlanes, positive, Fintype.card_subtype] using
    Fintype.sum_option (fun i : Half m => if t i = 1 then (1 : ℕ) else 0)

private theorem positivePlanes_eq_iff {z t : PairSigns m} (h : z none = t none) :
    positivePlanes z = positivePlanes t ↔ positive z = positive t := by
  rw [positivePlanes_eq, positivePlanes_eq, h, Nat.add_left_cancel_iff]

/-- Ordinary planes of each sign can be matched independently. -/
theorem exists_pullSigns_iff (t z : PairSigns m) :
    (∃ w : SignedOrder m, w.pullSigns t = z) ↔
      z none = t none ∧ positivePlanes z = positivePlanes t := by
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨rfl, Fintype.card_congr (w.index.subtypeEquiv fun _ => Iff.rfl)⟩
  · rintro ⟨hlast, hcount⟩
    let e : {i : Fin m // z (some i) = 1} ≃ {i : Fin m // t (some i) = 1} :=
      Fintype.equivOfCardEq ((positivePlanes_eq_iff hlast).mp hcount)
    refine ⟨(e.extendSubtype, fun _ => false), ?_⟩
    funext i
    cases i with
    | none => exact hlast.symm
    | some i =>
      change t (some (e.extendSubtype i)) = z (some i)
      by_cases hi : z (some i) = 1
      · exact (e.extendSubtype_mem i hi).trans hi.symm
      · exact (Int.units_ne_iff_eq_neg.mp (e.extendSubtype_not_mem i hi)).trans
          (Int.units_ne_iff_eq_neg.mp hi).symm

/-- An assignment is determined by its set of positive ordinary indices. -/
theorem card_assignments (t : PairSigns m) :
    Fintype.card (Assignments t) = Nat.choose m (positive t) := by
  let pos (z : PairSigns m) := Finset.univ.filter fun i : Fin m => z (some i) = 1
  have card_pos (z : PairSigns m) : (pos z).card = positive z :=
    (Fintype.card_subtype _).symm
  let signs (s : Finset (Fin m)) : PairSigns m := fun
    | none => t none
    | some i => if i ∈ s then 1 else -1
  have pos_signs (s : Finset (Fin m)) : pos (signs s) = s := by
    ext i
    by_cases hi : i ∈ s <;> simp [pos, signs, hi]
  have signs_pos (z : Assignments t) : signs (pos z.val) = z.val := by
    funext i
    cases i with
    | none => exact z.property.1.symm
    | some i =>
      rcases Int.units_eq_one_or (z.val (some i)) with hi | hi <;> simp [signs, pos, hi]
  calc
    _ = Fintype.card {s : Finset (Fin m) // s.card = positive t} := by
      refine Fintype.card_congr
        { toFun := fun z => ⟨pos z.val, (card_pos z.val).trans
            ((positivePlanes_eq_iff z.property.1).mp z.property.2)⟩
          invFun := fun s => ⟨signs s.val, rfl, ?_⟩
          left_inv := fun z => Subtype.ext (signs_pos z)
          right_inv := fun s => Subtype.ext (pos_signs s.val) }
      rw [positivePlanes_eq_iff (show signs s.val none = t none from rfl),
        ← card_pos, pos_signs, s.property]
    _ = _ := by rw [Fintype.card_finset_len, Fintype.card_fin]

end EllipticSum

/-- The orbit and size of the outer index set of the double elliptic Weyl sum. -/
theorem realEllipticWeylSum : RealEllipticWeylSumStatement := by
  intro m t
  exact ⟨EllipticSum.exists_pullSigns_iff t, EllipticSum.card_assignments t⟩

end Langlands.Endoscopy.Real
