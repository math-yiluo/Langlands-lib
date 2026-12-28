import Langlands.Endoscopy.Weighted.FacetPullback

/-! # Subdivision by crossings of shifted coordinate valuations -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open Nonstandard

universe i x y r
variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  {v w : ToralPoint D ℚ} {e : ℕ}

/-- The shift of a valuation in a toral coordinate or a root coordinate. -/
def coordShift (v : ToralPoint D ℚ) : Option R → ℚ
  | none => 0
  | some a => v (D.datum.root a)

/-- A strict comparison of shifted grid values at `v` remains weakly true at `w`.
This permits ties at either endpoint. -/
def NoCrossing (R : Set D.I) (e : ℕ) (v w : ToralPoint D ℚ) : Prop :=
  ∀ (a b : Option R) (s t : ℚ), OnGrid e s → OnGrid e t →
    s + coordShift v a < t + coordShift v b → s + coordShift w a ≤ t + coordShift w b

theorem NoCrossing.symm (h : NoCrossing R e v w) : NoCrossing R e w v := by
  intro a b s t hs ht hab
  exact le_of_not_gt fun hba => hab.not_ge (h b a t s ht hs hba)

namespace NoCrossing

private theorem grid_family {J : Type*} [Finite J] (f : J → ℚ) :
    ∃ n : ℕ, 0 < n ∧ ∀ j, OnGrid n (f j) := by
  classical
  let _ := Fintype.ofFinite J
  refine ⟨∏ j, (f j).den, Finset.prod_pos fun j _ => (f j).pos, fun j => ?_⟩
  exact (show OnGrid (f j).den (f j) from ⟨_, Rat.mul_den_eq_num _⟩).mono
    (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))

private theorem grid_times {J : Type*} [Finite J] (he : 0 < e) (A B : J → ℚ) :
    ∃ n : ℕ, 0 < n ∧ ∀ j z, OnGrid e z → OnGrid n ((z - A j) / B j) := by
  obtain ⟨a, ha, hua⟩ := grid_family (fun j => 1 / (e * B j))
  obtain ⟨b, hb, hub⟩ := grid_family (fun j => A j / B j)
  refine ⟨a * b, mul_pos ha hb, fun j z hz => ?_⟩
  rw [sub_div]
  refine OnGrid.sub ?_ ((hub j).mono (dvd_mul_left b a))
  obtain ⟨m, hm⟩ := hz
  obtain ⟨l, hl⟩ := (hua j).mono (dvd_mul_right a b)
  refine ⟨m * l, ?_⟩
  have he' : (e : ℚ) ≠ 0 := by positivity
  rw [Int.cast_mul, ← hm, ← hl, mul_assoc, ← mul_assoc (e : ℚ),
    mul_one_div, show (e : ℚ) / (e * B j) = 1 / B j from by
      simpa only [mul_one] using mul_div_mul_left 1 (B j) he']
  ring

private theorem step {n l : ℕ} (hn : 0 < n) {A B z : ℚ}
    (hg : OnGrid n ((z - A) / B)) (h : A + l / (n : ℚ) * B < z) :
    A + ((l : ℚ) + 1) / (n : ℚ) * B ≤ z := by
  by_contra! h'
  have hn' : (0 : ℚ) < n := by positivity
  have hh : (l : ℚ) * B < (z - A) * n := by
    rw [← div_lt_iff₀ hn', mul_div_right_comm]
    linarith
  have hh' : (z - A) * n < ((l : ℚ) + 1) * B := by
    rw [← lt_div_iff₀ hn', mul_div_right_comm]
    linarith
  have hB : 0 < B := by linarith
  obtain ⟨m, hm⟩ := hg
  rw [div_mul_eq_mul_div, div_eq_iff hB.ne'] at hm
  rw [hm] at hh hh'
  have h₁ : (l : ℤ) < m := by exact_mod_cast (lt_of_mul_lt_mul_right hh hB.le)
  have h₂ : m < (l : ℤ) + 1 := by exact_mod_cast (lt_of_mul_lt_mul_right hh' hB.le)
  omega

/-- A uniform finite subdivision on which all comparisons of shifted grid
values have no strict reversal, including comparisons with the toral part. -/
theorem subdivide {t : Transport R k} (he : 0 < e) (hv : t.Position v) (hw : t.Position w) :
    ∃ (n : ℕ) (p : ℕ → ToralPoint D ℚ), p 0 = v ∧ p n = w ∧
      (∀ l, t.Position (p l)) ∧ ∀ l, NoCrossing R e (p l) (p (l + 1)) := by
  let A := fun j : Option R × Option R => coordShift v j.1 - coordShift v j.2
  let B := fun j : Option R × Option R => coordShift w j.1 - coordShift w j.2 - A j
  obtain ⟨n, hn, hn'⟩ := grid_times he A B
  let p := fun l : ℕ => v + ((l : ℚ) / n) • (w - v)
  have hp (l : ℕ) (a : Option R) : coordShift (p l) a =
      coordShift v a + l / (n : ℚ) * (coordShift w a - coordShift v a) := by
    cases a <;> simp [coordShift, p]
  refine ⟨n, p, by simp [p], by simp [p, hn.ne'], ?_, ?_⟩
  · intro l τ a
    have ht := hv τ a
    have ht' := hw τ a
    simp only [p, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
    rw [show w (D.datum.root (t.index τ a)) - v (D.datum.root (t.index τ a)) =
      w (D.datum.root a) - v (D.datum.root a) by linarith]
    linarith
  · intro l a b s u hs hu h
    have hf (j : ℕ) : A (a, b) + j / (n : ℚ) * B (a, b) =
        coordShift (p j) a - coordShift (p j) b := by
      rw [hp, hp]
      dsimp [A, B]
      ring
    have hstep := step (l := l) hn (hn' (a, b) (u - s) (hu.sub hs))
      (by rw [hf]; linarith)
    rw [← Nat.cast_one (R := ℚ), ← Nat.cast_add, hf] at hstep
    linarith

/-- For each depth at `w`, find a depth at `v` whose weak and strict
bounds enclose the given bounds on the whole grid. -/
theorem exists_cut (h : NoCrossing R e v w) (he : 0 < e) (d : ℚ) :
    ∃ s : ℚ, ∀ (a : Option R) (z : ℚ), OnGrid e z →
      (cuts R a (w, d) ≤ z → cuts R a (v, s) ≤ z) ∧
      (cuts R a (v, s) < z → cuts R a (w, d) ≤ z) := by
  have he' : (0 : ℚ) < e := by positivity
  have ceil (a : Option R) : ∃ q : ℚ, OnGrid e q ∧ d ≤ q + coordShift w a ∧
      ∀ z : ℚ, OnGrid e z → d ≤ z + coordShift w a → q ≤ z := by
    let m := ⌈(d - coordShift w a) * e⌉
    refine ⟨m / (e : ℚ), ⟨m, div_mul_cancel₀ _ he'.ne'⟩, ?_, ?_⟩
    · rw [← sub_le_iff_le_add, le_div_iff₀ he']
      exact Int.le_ceil _
    · rintro z ⟨n, hn⟩ hz
      rw [div_le_iff₀ he', hn, Int.cast_le]
      apply Int.ceil_le.mpr
      rw [← hn]
      exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr hz) he'.le
  choose q hq hd hmin using ceil
  obtain ⟨b, -, hb⟩ := Set.exists_min_image Set.univ (fun a => q a + coordShift v a)
    (Set.toFinite _) ⟨none, Set.mem_univ _⟩
  have hc (a : Option R) (p : ToralPoint D ℚ) (t : ℚ) :
      cuts R a (p, t) = t - coordShift p a := by
    cases a <;> simp [cuts, coordShift]
  refine ⟨q b + coordShift v b, fun a z hz => ?_⟩
  rw [hc, hc, sub_le_iff_le_add, sub_le_iff_le_add, sub_lt_iff_lt_add]
  exact ⟨fun ha => (hb a (Set.mem_univ _)).trans (add_le_add (hmin a z hz ha) le_rfl),
    fun ha => (hd b).trans (h b a _ _ (hq b) hz ha)⟩

end NoCrossing

namespace Chart.Coordinates

private theorem gridded_bound {K L : Type*} [Field K] [Field L] (G : GradedField K L)
    {a b : ℚ} {z : K} (hz : ∀ q : ℚ, G.val z = q → OnGrid e q)
    (hc : ∀ q, OnGrid e q → (a ≤ q → b ≤ q) ∧ (b < q → a ≤ q)) :
    ((a : WithTop ℚ) ≤ G.val z → (b : WithTop ℚ) ≤ G.val z) ∧
    ∀ h : z ∈ G.piece b, (a : WithTop ℚ) ≤ G.val z ↔ (b < a → G.reduce b ⟨z, h⟩ = 0) := by
  have hm : ((a : WithTop ℚ) ≤ G.val z → (b : WithTop ℚ) ≤ G.val z) ∧
      ((b : WithTop ℚ) < G.val z → (a : WithTop ℚ) ≤ G.val z) := by
    by_cases ht : G.val z = ⊤
    · simp [ht]
    obtain ⟨q, hq⟩ := WithTop.ne_top_iff_exists.mp ht
    rw [← hq, WithTop.coe_le_coe, WithTop.coe_le_coe, WithTop.coe_lt_coe]
    exact hc q (hz q hq.symm)
  refine ⟨hm.1, fun h => ?_⟩
  rw [G.ker_reduce]
  constructor
  · exact fun ha hba => lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hba) ha
  · intro hb
    rcases lt_or_ge b a with hba | hab
    · exact hm.2 (hb hba)
    · exact (WithTop.coe_le_coe.mpr hab).trans ((G.mem_piece b z).mp h)

universe u
variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {C : Chart R P} {f : C.Coordinates}
  {t : Transport R k} {d s : ℚ}

/-- At nearby positions with the indicated bounds, membership in the lattice
at `w,d` is detected by a support condition on the grade at `v,s`. -/
theorem Gridded.detect (hg : f.Gridded e)
    (hc : ∀ (a : Option R) (z : ℚ), OnGrid e z →
      (cuts R a (w, d) ≤ z → cuts R a (v, s) ≤ z) ∧
      (cuts R a (v, s) < z → cuts R a (w, d) ≤ z))
    (hs : (f.leading v s).range ≤ t.grade v s) :
    f.lattice w d ≤ f.lattice v s ∧
      ∀ X : f.lattice v s, X.val ∈ f.lattice w d ↔ f.reduce v s t hs X ∈ t.allowed w d v s := by
  have ht (X : RationalLie.Space C.G) (χ : D.X) :=
    gridded_bound P.graded (a := d) (b := s) (hg.1 X χ) (hc none)
  have hr (X : RationalLie.Space C.G) (a : R) :=
    gridded_bound P.graded (a := rootDepth w d a) (b := rootDepth v s a) (hg.2 X a) (hc (some a))
  constructor
  · intro X hX
    obtain ⟨h₁, h₂⟩ := (f.mem_lattice w d X).mp hX
    exact (f.mem_lattice v s X).mpr
      ⟨fun χ => (ht X χ).1 (h₁ χ), fun a => (hr X a).1 (h₂ a)⟩
  · intro X
    rw [f.mem_lattice]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact ⟨fun h => LinearMap.ext fun χ => ((ht X.val χ).2 (X.property.1 χ)).mp (h₁ χ) h,
        fun a => ((hr X.val a).2 (X.property.2 a)).mp (h₂ a)⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨fun χ => ((ht X.val χ).2 (X.property.1 χ)).mpr
        fun h => DFunLike.congr_fun (h₁ h) χ,
        fun a => ((hr X.val a).2 (X.property.2 a)).mpr (h₂ a)⟩

end Chart.Coordinates
end Langlands.Endoscopy.Weighted.Facet
