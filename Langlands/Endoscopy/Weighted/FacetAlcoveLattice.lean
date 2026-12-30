import Langlands.Endoscopy.Weighted.FacetHeckeFormula
import Langlands.Endoscopy.Weighted.FacetQuotients

/-! # The strict depth-zero lattice is constant on chart alcoves -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj RationalLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 120000

/-- First contact with a finite family of affine inequalities. Infinite
bounds never contribute a contact. -/
private theorem first_contact {J : Type*} [Finite J] (a b : J → ℚ) (q : J → WithTop ℚ)
    (ha : ∀ j, (a j : WithTop ℚ) < q j) (hb : ∃ j, q j ≤ (b j : WithTop ℚ)) :
    ∃ s : ℚ, s ∈ Set.Icc (0 : ℚ) 1 ∧
      (∀ j, ((a j + s * (b j - a j) : ℚ) : WithTop ℚ) ≤ q j) ∧
      ∃ j, ((a j + s * (b j - a j) : ℚ) : WithTop ℚ) = q j := by
  let M := {j : J // q j ≤ (b j : WithTop ℚ)}
  have hex (j : M) : ∃ r : ℚ, (r : WithTop ℚ) = q j :=
    WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top WithTop.coe_ne_top j.property)
  choose r hr using hex
  have h₁ (j : M) : a j < r j := WithTop.coe_lt_coe.mp (by rw [hr]; exact ha j)
  have h₂ (j : M) : r j ≤ b j := WithTop.coe_le_coe.mp (by rw [hr]; exact j.property)
  have hpos (j : M) : 0 < b j - a j := sub_pos.mpr ((h₁ j).trans_le (h₂ j))
  let f (j : M) := (r j - a j) / (b j - a j)
  obtain ⟨j, hj⟩ := hb
  obtain ⟨k, -, hk⟩ := Set.exists_min_image (Set.univ : Set M) f (Set.finite_univ)
    ⟨⟨j, hj⟩, Set.mem_univ _⟩
  have hf : 0 < f k := div_pos (sub_pos.mpr (h₁ k)) (hpos k)
  have hf' : f k ≤ 1 := (div_le_one (hpos k)).mpr (by linarith [h₂ k])
  refine ⟨f k, ⟨hf.le, hf'⟩, fun j => ?_, k, ?_⟩
  · by_cases hj : q j ≤ (b j : WithTop ℚ)
    · let l : M := ⟨j, hj⟩
      rw [← show (r l : WithTop ℚ) = q j from hr l, WithTop.coe_le_coe]
      have h : f k * (b j - a j) ≤ r l - a j := (le_div_iff₀ (hpos l)).mp (hk l (Set.mem_univ _))
      linarith
    · rcases le_total (a j) (b j) with h | h
      · refine le_trans (WithTop.coe_le_coe.mpr ?_) (lt_of_not_ge hj).le
        linarith [mul_le_of_le_one_left (sub_nonneg.mpr h) hf']
      · refine le_trans (WithTop.coe_le_coe.mpr ?_) (ha j).le
        linarith [mul_nonpos_of_nonneg_of_nonpos hf.le (sub_nonpos.mpr h)]
  · rw [← hr, WithTop.coe_eq_coe]
    dsimp only [f]
    rw [div_mul_cancel₀ _ (hpos k).ne', add_sub_cancel]

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {t : Transport R k} {v w : ToralPoint D ℚ}

namespace Chart.Coordinates

variable (f : C.Coordinates)

/-- Leaving the strict lattice forces a wall on the segment. -/
theorem strict_zero_le_of_sameAlcove (hC : C.Realizes t) (hv : t.Position v)
    (hw : t.Position w) (h : t.SameAlcove v w) : f.strict v 0 ≤ f.strict w 0 := by
  intro X hX
  obtain ⟨ht, hr⟩ := (f.mem_strict v 0 X).mp hX
  refine (f.mem_strict w 0 X).mpr ⟨ht, ?_⟩
  by_contra! hbad
  obtain ⟨s, hs, hle, a, ha⟩ := first_contact (rootDepth v 0) (rootDepth w 0)
    (fun b => P.graded.val ((f.coords X).2 b)) hr hbad
  let p := v + s • (w - v)
  have hp : t.Position p := by
    intro τ b
    simp only [p, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
    rw [eq_sub_of_add_eq (hv τ b), eq_sub_of_add_eq (hw τ b)]
    ring
  have he (b : R) : rootDepth p 0 b = rootDepth v 0 b + s * (rootDepth w 0 b - rootDepth v 0 b) := by
    simp only [p, rootDepth, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      smul_eq_mul]
    ring
  have hXp : X ∈ f.lattice p 0 := (f.mem_lattice p 0 X).mpr
    ⟨fun χ => (ht χ).le, fun b => by rw [he]; exact hle b⟩
  rw [← he] at ha
  have hocc : t.Occurs p 0 a := by
    refine ⟨f.leading p 0 ⟨X, hXp⟩, ?_, ?_⟩
    · rw [← hC.leading_range 0 hp f]
      exact ⟨_, rfl⟩
    · intro hzero
      have hlt := (P.graded.ker_reduce _ ⟨(f.coords X).2 a, hXp.2 a⟩).mp hzero
      exact (ne_of_lt hlt) ha
  have hne : v ∉ t.rootLevel a (p (D.datum.root a)) := by
    rintro ⟨-, heq⟩
    have hh : rootDepth v 0 a = rootDepth p 0 a := by rw [rootDepth, rootDepth, heq]
    exact (ne_of_lt (hr a)) (by rw [hh]; exact ha)
  have hmem : p ∈ t.rootLevel a (p (D.datum.root a)) := ⟨hp, rfl⟩
  exact h _ ⟨a, _, rfl, ⟨p, hmem, hocc⟩, v, hv, hne⟩
    ⟨p, by rw [segment_eq_image']; exact ⟨s, hs, rfl⟩, hmem⟩

/-- The rational lattice at depth `0+` is constant on the alcove. -/
theorem strict_zero_eq_of_sameAlcove (hC : C.Realizes t) (hv : t.Position v)
    (hw : t.Position w) (h : t.SameAlcove v w) : f.strict v 0 = f.strict w 0 := by
  refine le_antisymm (f.strict_zero_le_of_sameAlcove hC hv hw h)
    (f.strict_zero_le_of_sameAlcove hC hw hv ?_)
  intro H hH
  rw [segment_symm]
  exact h H hH

private theorem grid_bound {e : ℕ} (he : 0 < e) {a : ℚ} (ha : OnGrid e a)
    {q : WithTop ℚ} (hq : ∀ t : ℚ, q = t → OnGrid e t)
    (h : (a : WithTop ℚ) < q) {d : ℚ} (hd : d ≤ 1 / (e : ℚ)) :
    ((a + d : ℚ) : WithTop ℚ) ≤ q := by
  induction q using WithTop.recTopCoe with
  | top => exact le_top
  | coe b =>
    have he' : (0 : ℚ) < e := by positivity
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hq b rfl
    have hmn : m < n := by
      rw [WithTop.coe_lt_coe, ← mul_lt_mul_iff_left₀ he', hm, hn] at h
      exact_mod_cast h
    apply WithTop.coe_le_coe.mpr
    apply le_trans (add_le_add_right hd a)
    rw [← mul_le_mul_iff_left₀ he', add_mul, div_mul_cancel₀ _ he'.ne', hm, hn]
    exact_mod_cast Int.add_one_le_iff.mpr hmn

/-- The positive depths where the weak lattice gives the strict depth-zero lattice. -/
def strictZeroDepths (v : ToralPoint D ℚ) : Set ℚ :=
  {d | 0 < d ∧ f.lattice v d = f.strict v 0}

/-- At a fixed position of a realized chart all sufficiently small positive
rational depths give the strict depth-zero lattice. -/
theorem exists_Ioc_subset_strictZeroDepths (hC : C.Realizes t) (v : ToralPoint D ℚ) :
    ∃ ε : ℚ, 0 < ε ∧ Set.Ioc 0 ε ⊆ f.strictZeroDepths v := by
  classical
  obtain ⟨e, he, -, -, hg⟩ := denominatorStatement hC f
  let _ := Fintype.ofFinite R
  let n := e * ∏ a : R, (rootDepth v 0 a).den
  have hn : 0 < n := Nat.mul_pos he (Finset.prod_pos fun a _ => (rootDepth v 0 a).pos)
  have hgrid := Gridded.mono (show f.Gridded e from hg) (show e ∣ n from dvd_mul_right _ _)
  have hr (a : R) : OnGrid n (rootDepth v 0 a) :=
    (show OnGrid (rootDepth v 0 a).den (rootDepth v 0 a) from ⟨_, Rat.mul_den_eq_num _⟩).mono
      (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ a)) _)
  refine ⟨1 / (n : ℚ), by positivity, ?_⟩
  rintro d ⟨hd, hd'⟩
  refine ⟨hd, le_antisymm ?_ ?_⟩
  · simpa only [zero_add] using f.lattice_add_le_strict (v := v) (d := 0) hd
  · intro X hX
    obtain ⟨ht, ha⟩ := (f.mem_strict v 0 X).mp hX
    refine (f.mem_lattice v d X).mpr ⟨fun χ => ?_, fun a => ?_⟩
    · simpa only [zero_add] using grid_bound hn (show OnGrid n 0 from ⟨0, by simp⟩)
        (hgrid.1 X χ) (ht χ) hd'
    · rw [show rootDepth v d a = rootDepth v 0 a + d by unfold rootDepth; ring]
      exact grid_bound hn (hr a) (hgrid.2 X a) (ha a) hd'

theorem exists_lattice_eq_strict_zero (hC : C.Realizes t) (v : ToralPoint D ℚ) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ d : ℚ, 0 < d → d ≤ ε → f.lattice v d = f.strict v 0 := by
  obtain ⟨ε, hε, h⟩ := f.exists_Ioc_subset_strictZeroDepths hC v
  exact ⟨ε, hε, fun d hd hd' => (h (show d ∈ Set.Ioc 0 ε from ⟨hd, hd'⟩)).2⟩

/-- Two positions in the same alcove give equal lattices on a common
interval of small positive depths. -/
theorem lattice_eq_of_sameAlcove (hC : C.Realizes t) (hv : t.Position v)
    (hw : t.Position w) (h : t.SameAlcove v w) :
    ∃ ε : ℚ, 0 < ε ∧ ∀ d : ℚ, 0 < d → d ≤ ε → f.lattice v d = f.lattice w d := by
  obtain ⟨a, ha, h₁⟩ := f.exists_lattice_eq_strict_zero hC v
  obtain ⟨b, hb, h₂⟩ := f.exists_lattice_eq_strict_zero hC w
  refine ⟨min a b, lt_min ha hb, fun d hd hle => ?_⟩
  rw [h₁ d hd (le_min_iff.mp hle).1, h₂ d hd (le_min_iff.mp hle).2,
    f.strict_zero_eq_of_sameAlcove hC hv hw h]

end Chart.Coordinates
end Langlands.Endoscopy.Weighted.Facet
