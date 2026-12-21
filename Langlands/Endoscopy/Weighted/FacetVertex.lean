import Langlands.Endoscopy.Weighted.FacetEndpoint
import Langlands.Endoscopy.Weighted.ToralLabel
import Langlands.Endoscopy.Weighted.GoodPrime

/-! # Prime-integral representatives of split vertices -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open Nonstandard

universe i x y

variable {D : BasedDatum} {p e : ℕ}

/-- A rational point of the cocharacter space over the localization at `p`. -/
def TamePoint (p : ℕ) (v : ToralPoint D ℚ) : Prop := ∀ χ, ¬ p ∣ (v χ).den

theorem OnGrid.den_dvd {x : ℚ} (h : OnGrid e x) : x.den ∣ e := by
  obtain ⟨m, hm⟩ := h
  by_cases he : e = 0
  · simp [he]
  have hx : x = Rat.divInt m e := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, eq_div_iff (by exact_mod_cast he)]
    exact hm
  rw [hx]
  exact Int.natCast_dvd_natCast.mp (Rat.den_dvd m e)

theorem OnGrid.primeDen {x : ℚ} (h : OnGrid e x) (he : ¬ p ∣ e) : ¬ p ∣ x.den :=
  fun hx => he (hx.trans h.den_dvd)

theorem primeDen_add (hp : p.Prime) {a b : ℚ} (ha : ¬ p ∣ a.den) (hb : ¬ p ∣ b.den) :
    ¬ p ∣ (a + b).den :=
  fun h => (hp.dvd_mul.mp (h.trans (Rat.add_den_dvd _ _))).elim ha hb

theorem primeDen_sub (hp : p.Prime) {a b : ℚ} (ha : ¬ p ∣ a.den) (hb : ¬ p ∣ b.den) :
    ¬ p ∣ (a - b).den :=
  fun h => (hp.dvd_mul.mp (h.trans (Rat.sub_den_dvd _ _))).elim ha hb

theorem primeDen_mul (hp : p.Prime) {a b : ℚ} (ha : ¬ p ∣ a.den) (hb : ¬ p ∣ b.den) :
    ¬ p ∣ (a * b).den :=
  fun h => (hp.dvd_mul.mp (h.trans (Rat.mul_den_dvd _ _))).elim ha hb

theorem primeDen_inv_nat (he : ¬ p ∣ e) : ¬ p ∣ (e : ℚ)⁻¹.den := by
  have h : e ≠ 0 := fun hz => he (hz ▸ dvd_zero _)
  exact OnGrid.primeDen ⟨1, by simp [h]⟩ he

theorem primeDen_sum (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (h : ∀ i ∈ s, ¬ p ∣ (f i).den) : ¬ p ∣ (∑ i ∈ s, f i).den := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact primeDen_add hp (h i (Finset.mem_insert_self ..))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- The torus cut is the depth. The root cuts subtract the root value. -/
def cuts (R : Set D.I) : Option R → (ToralPoint D ℚ × ℚ) →ₗ[ℚ] ℚ
  | none => LinearMap.snd ℚ _ _
  | some a =>
    { toFun := fun x => x.2 - x.1 (D.datum.root a)
      map_add' := by intros; simp; abel
      map_smul' := by intros; simp [mul_sub] }

theorem cuts_none (R : Set D.I) (v : ToralPoint D ℚ) (r : ℚ) :
    cuts R none (v, r) = r := rfl

theorem cuts_some {R : Set D.I} (a : R) (v : ToralPoint D ℚ) (r : ℚ) :
    cuts R (some a) (v, r) = r - v (D.datum.root a) := rfl

/-- A split vertex has prime-integral depth and can be represented by a
prime-integral apartment position, keeping all subsystem root values fixed. -/
def TameVertexStatement : Prop :=
  ∀ {D : BasedDatum.{i,x,y}} {N p e : ℕ}, WaldspurgerGood N p → Module.finrank ℤ D.X ≤ N →
    0 < e → ¬ p ∣ e → ∀ (R : Set D.I) (v : ToralPoint D ℚ) (r : ℚ),
      IsVertex (cuts R) e (v, r) → ¬ p ∣ r.den ∧
        ∃ u : ToralPoint D ℚ, TamePoint p u ∧
          ∀ a : R, u (D.datum.root a) = v (D.datum.root a)

end Langlands.Endoscopy.Weighted.Facet
