import Langlands.Endoscopy.Weighted.RegularSplitCartan.Proof
import Langlands.Endoscopy.Weighted.PairedLocal
import Langlands.Ngo.ToralInertia

/-! # The rational regular value at a split place at infinity -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Langlands.Ngo.Nonstandard
open scoped TensorProduct

variable {k : Type*} [Field k] {D A B : BasedDatum} {ψ : Isogeny A B}

/-- A split Cartan value in character coordinates over the field of constants. -/
structure InfinityCartan (D : BasedDatum) (k : Type*) [Field k] where
  point : ToralPoint D k
  regular : ToralRegular point

namespace InfinityCartan

/-- Scalar extension of the integral character pairing. -/
def evaluate (D : BasedDatum) (k : Type*) [Field k] : SplitCartan k D.Y →ₗ[k] ToralPoint D k :=
  LinearMap.liftBaseChange k
    ((LinearMap.llcomp ℤ D.X ℤ k (Algebra.linearMap ℤ k)).comp D.datum.flip.toLinearMap)

theorem eval_root (t : SplitCartan k D.Y) (i : D.I) :
    evaluate D k t (D.datum.root i) = rootDifferential k D.datum i t := by
  induction t using TensorProduct.inductionOn with
  | add _ _ hx hy => rw [map_add, map_add, LinearMap.add_apply, hx, hy]
  | tmul a y =>
    rw [evaluate, rootDifferential, LinearMap.liftBaseChange_tmul, LinearMap.liftBaseChange_tmul]
    rfl

def ofSplit (t : SplitCartan k D.Y) (h : IsRegularSplitCartan D.datum t) : InfinityCartan D k :=
  ⟨evaluate D k t, fun i => by rw [eval_root]; exact h i⟩

private theorem two_unit (D : BasedDatum) (i : D.I) (hw : IsUnit (Nat.card D.datum.weylGroup : k)) :
    IsUnit (2 : k) := by
  have hd := orderOf_dvd_natCard (RootPairing.weylGroup.ofIdx D.datum i)
  rw [orderOf_eq_prime (Ngo.ToralWeyl.reflection_sq D.datum i)
    (Ngo.ToralWeyl.reflection_ne D.datum i)] at hd
  exact isUnit_of_dvd_unit (by simpa using (Nat.cast_dvd_cast hd :
    (↑(2 : ℕ) : k) ∣ (Nat.card D.datum.weylGroup : k))) hw

variable [Finite k]

/-- A sufficient size bound at infinity. In the torus case zero suffices. -/
theorem nonempty (D : BasedDatum) (k : Type*) [Field k] [Finite k]
    (hw : IsUnit (Nat.card D.datum.weylGroup : k)) (hq : Nat.card D.I < Nat.card k) :
    Nonempty (InfinityCartan D k) := by
  cases isEmpty_or_nonempty D.I with
  | inl h => exact ⟨0, fun i => (h.false i).elim⟩
  | inr h =>
    have : NeZero (2 : k) := ⟨(two_unit D h.some hw).ne_zero⟩
    obtain ⟨t, ht⟩ := (regularSplitCartan D.I D.X D.Y D.datum k).2 hq
    exact ⟨ofSplit t ht⟩

/-- A single size bound suffices on the paired side as the root lines correspond. -/
theorem paired {Γ : Type*} [Group Γ] [Finite Γ] (ρ : CommonAction ψ Γ)
    (k : Type*) [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hp : ρ.GoodAt p) (hq : Nat.card A.I < Nat.card k) :
    ∃ (X : InfinityCartan A k) (Y : InfinityCartan B k), PairedPoint ψ X.point Y.point := by
  have unit (n : ℕ) (hn : ¬p ∣ n) : IsUnit (n : k) := by
    rwa [isUnit_iff_ne_zero, Ne, CharP.cast_eq_zero_iff k p]
  have hw := unit (Nat.card A.datum.weylGroup) (fun h => hp.2.1 (dvd_mul_of_dvd_left h _))
  obtain ⟨s, hs⟩ := exists_matching_lines ψ
  cases isEmpty_or_nonempty A.I with
  | inl h =>
    exact ⟨⟨0, fun i => (h.false i).elim⟩, ⟨0, fun j => (h.false (s j)).elim⟩, fun _ _ _ => rfl⟩
  | inr h =>
    obtain ⟨X⟩ := nonempty A k hw hq
    have hu := (padicComparison ψ p).mpr hp.1
    have ht : ToralUnits ψ k := ⟨unit _ hu.2.1, unit _ hu.2.2, two_unit A h.some hw⟩
    refine ⟨X, ⟨toralTransport ψ k ht X.point, fun j => ?_⟩, PairedPoint.transport ht X.point⟩
    exact mt (toralTransport_zero_iff ht X.point (hs j)).mpr (X.regular (s j))

/-- For the four split type C₂ hyperplanes the exact odd-field threshold is three. -/
theorem cTwo_iff (k : Type*) [Field k] [Finite k] [NeZero (2 : k)] :
    (∃ t : k × k, ∀ i, cTwoForms k i t ≠ 0) ↔ 3 < Nat.card k := by
  classical
  let := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card]
  constructor
  · rintro ⟨⟨x,y⟩, h⟩
    have hx : x ≠ 0 := by simpa [cTwoForms, NeZero.ne (2 : k)] using h 0
    have hy : y ≠ 0 := by simpa [cTwoForms, NeZero.ne (2 : k)] using h 1
    have hxy : x ≠ y := by simpa [cTwoForms, sub_eq_zero] using h 3
    have hny : -x ≠ y := by simpa [cTwoForms, neg_eq_iff_add_eq_zero, add_comm] using h 2
    have hnx : -x ≠ x := fun e => mul_ne_zero (NeZero.ne (2 : k)) hx
      (by rw [two_mul, ← neg_eq_iff_add_eq_zero]; exact e)
    have he : ({-x,x,y,0} : Finset k).card = 4 := by
      simp [Finset.card_insert_of_notMem, hx, hy, hxy, hny, hnx]
    exact lt_of_lt_of_le (by rw [he]; decide) (Finset.card_le_univ ({-x,x,y,0} : Finset k))
  · intro h
    have hlt : ({0,1,-1} : Finset k).card < (Finset.univ : Finset k).card := by
      rw [Finset.card_univ]
      exact lt_of_le_of_lt (by apply le_trans (Finset.card_insert_le _ _)
                               exact Nat.succ_le_succ (by simpa using Finset.card_insert_le (1 : k) {-1})) h
    obtain ⟨y, _, hy⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hy
    refine ⟨(1, y), ?_⟩
    intro i
    fin_cases i
    · simpa [cTwoForms] using NeZero.ne (2 : k)
    · simpa [cTwoForms] using mul_ne_zero (NeZero.ne (2 : k)) hy.1
    · simpa [cTwoForms, eq_neg_iff_add_eq_zero, add_comm] using hy.2.2
    · simpa [cTwoForms, sub_eq_zero] using Ne.symm hy.2.1

/-- For split type C₂ the Weyl order test alone cannot provide the point at infinity. -/
theorem cTwo_three : CTwoObstruction := by
  refine ⟨by decide, ?_, ?_⟩
  · simp only [Prod.exists]
    decide
  · let : NeZero (2 : ZMod 3) := ⟨by decide⟩
    rw [cTwo_iff, Nat.card_eq_fintype_card, ZMod.card]
    decide

end InfinityCartan
end Langlands.Endoscopy.Weighted
