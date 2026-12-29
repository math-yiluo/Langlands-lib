import Langlands.Endoscopy.Weighted.FacetWildDirections
import Langlands.Endoscopy.Weighted.FacetFixerSteps
import Langlands.Endoscopy.Weighted.FacetNearbyProof

/-! # Perturbing a rational position to tame root values -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Wild

open Filter _root_.Topology Nonstandard

universe i x y r
variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  {p e : ℕ} {v w u : ToralPoint D ℚ} {t : Transport R k}

/-- All strict comparisons of shifted grid values at `v` persist at `w`. -/
def Near (R : Set D.I) (e : ℕ) (v w : ToralPoint D ℚ) : Prop :=
  ∀ a b : Option R, CutClosure e (coordShift w a - coordShift w b)
    (coordShift v a - coordShift v b)

/-- Change of the coordinate shift, including the zero change of the toral block. -/
def changeAt (v w : ToralPoint D ℚ) (a : Option R) : ℚ := coordShift w a - coordShift v a

theorem cut_eq (v : ToralPoint D ℚ) (d : ℚ) (a : Option R) :
    cuts R a (v, d) = d - coordShift v a := by
  cases a <;> simp [cuts, coordShift]

theorem Near.strict (h : Near R e v w) (a b : Option R) {s q : ℚ}
    (hs : OnGrid e s) (hq : OnGrid e q)
    (hlt : s + coordShift v a < q + coordShift v b) :
    s + coordShift w a < q + coordShift w b := by
  by_contra! hge
  have := (h a b _ (hq.sub hs)).1 (by linarith)
  linarith

theorem Near.noCrossing (h : Near R e v w) : NoCrossing R e v w :=
  fun a b _ _ hs hq hlt => (h.strict a b hs hq hlt).le

/-- If a coordinate can occur in the grade, align the new depth with that
coordinate. The original cut vector lies in the closure of the new cell. -/
theorem Near.closure (h : Near R e v w) {d : ℚ} {a : Option R}
    (ha : OnGrid e (cuts R a (v, d))) :
    CellClosure (cuts R) e (w, d + changeAt v w a) (v, d) := by
  intro b
  rw [cut_eq] at ha
  rw [cut_eq, cut_eq, changeAt]
  convert (h a b).translate ha using 1 <;> ring

/-- Each old weak bound on all coordinates is exactly one new weak bound. -/
theorem Near.equal_cut (h : Near R e v w) (he : 0 < e) (d : ℚ) :
    ∃ s, ∀ (a : Option R) (z : ℚ), OnGrid e z →
      (cuts R a (v, d) ≤ z ↔ cuts R a (w, s) ≤ z) := by
  have he' : (0 : ℚ) < e := by positivity
  have ceil (a : Option R) : ∃ q : ℚ, OnGrid e q ∧ d ≤ q + coordShift v a ∧
      ∀ z : ℚ, OnGrid e z → d ≤ z + coordShift v a → q ≤ z := by
    let m := ⌈(d - coordShift v a) * e⌉
    refine ⟨m / (e : ℚ), ⟨m, div_mul_cancel₀ _ he'.ne'⟩, ?_, ?_⟩
    · rw [← sub_le_iff_le_add, le_div_iff₀ he']
      exact Int.le_ceil _
    · rintro z ⟨n, hn⟩ hz
      rw [div_le_iff₀ he', hn, Int.cast_le]
      apply Int.ceil_le.mpr
      rw [← hn]
      exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr hz) he'.le
  choose q hq hd hmin using ceil
  obtain ⟨b, -, hb⟩ := Set.exists_min_image Set.univ (fun a => q a + coordShift w a)
    (Set.toFinite _) ⟨none, Set.mem_univ _⟩
  refine ⟨q b + coordShift w b, fun a z hz => ?_⟩
  rw [cut_eq, cut_eq, sub_le_iff_le_add, sub_le_iff_le_add]
  exact ⟨fun ha => (hb a (Set.mem_univ _)).trans (add_le_add (hmin a z hz ha) le_rfl),
    fun ha => le_of_not_gt fun hlt => (h.strict a b hz (hq b) (hlt.trans_le (hd b))).not_ge ha⟩

private theorem small_inv (hp : p.Prime) {M : ℕ} (hM : 0 < M) {P : ℚ → Prop}
    (hP : ∀ᶠ δ in 𝓝 (0 : ℚ), P δ) :
    ∃ m : ℕ, M ∣ m ∧ ¬ p ∣ m + 1 ∧ P ((m + 1 : ℕ) : ℚ)⁻¹ := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hP
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  have hpm : p ∣ p * M * n := dvd_mul_of_dvd_left (dvd_mul_right p M) n
  have hpos : 0 < ((↑(p * M * n + 1) : ℚ)⁻¹) := by positivity
  refine ⟨p * M * n, dvd_mul_of_dvd_left (dvd_mul_left M p) n,
    (Nat.dvd_add_right hpm).not.mpr hp.not_dvd_one, hball ?_⟩
  rw [Rat.dist_eq, Rat.cast_zero, sub_zero, abs_of_pos (by exact_mod_cast hpos),
    Rat.cast_inv, Rat.cast_natCast, ← one_div, Nat.cast_add, Nat.cast_one]
  exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity)
    (add_le_add_left (by exact_mod_cast Nat.le_mul_of_pos_left n (Nat.mul_pos hp.pos hM)) _)) hn

private theorem shift_sub (v u : ToralPoint D ℚ) (δ : ℚ) (a : Option R) :
    coordShift (v - δ • u) a = coordShift v a - δ * coordShift u a := by
  cases a <;> simp [coordShift]

open private cutClosure_near from Langlands.Endoscopy.Weighted.FacetNearbyProof

/-- The new position may be chosen with tame root values and with the same
change on every pair of coordinates on which the invariant direction agrees. -/
theorem Invariant.nearby (hu : Invariant R p v u) (hp : p.Prime) (he : 0 < e)
    (hv : t.Position v) (hs : ∀ τ a, ¬ p ∣ (t.shift τ a).den) :
    ∃ w, t.Position w ∧ (∀ a : R, ¬ p ∣ (w (D.datum.root a)).den) ∧ Near R e v w ∧
      ∀ a b : Option R, coordShift u a = coordShift u b → changeAt v w a = changeAt v w b := by
  classical
  let := Fintype.ofFinite R
  let M := ∏ a : R, (u (D.datum.root a)).den
  have hM : 0 < M := Finset.prod_pos fun _ _ => Rat.den_pos _
  have hnear : ∀ᶠ δ in 𝓝 (0 : ℚ), Near R e v (v - δ • u) := by
    unfold Near
    apply eventually_all.mpr
    intro a
    apply eventually_all.mpr
    intro b
    filter_upwards [cutClosure_near he (coordShift v a - coordShift v b)
      (coordShift u b - coordShift u a)] with δ h
    rw [shift_sub, shift_sub]
    convert h using 1
    ring
  obtain ⟨m, hm, hpm, hn⟩ := small_inv hp hM hnear
  let δ := ((m + 1 : ℕ) : ℚ)⁻¹
  refine ⟨v - δ • u, ?_, ?_, hn, ?_⟩
  · intro τ a
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hu.index hp hv hs τ a]
    linarith [hv τ a]
  · intro a
    have hd : (u (D.datum.root a)).den ∣ M := Finset.dvd_prod_of_mem _ (Finset.mem_univ a)
    have hgrid : OnGrid m (u (D.datum.root a)) :=
      (show OnGrid (u (D.datum.root a)).den (u (D.datum.root a)) from
        ⟨_, Rat.mul_den_eq_num _⟩).mono (hd.trans hm)
    obtain ⟨z, hz⟩ := hgrid
    have hz' : ¬ p ∣ (z : ℚ).den := by simpa using hp.not_dvd_one
    have hd' := primeDen_add hp (hu.tame a) (primeDen_mul hp (primeDen_inv_nat hpm) hz')
    have heq : (v - δ • u) (D.datum.root a) = v (D.datum.root a) - u (D.datum.root a) +
        ((m + 1 : ℕ) : ℚ)⁻¹ * z := by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ← hz]
      unfold δ
      push_cast
      field_simp
      ring
    rwa [heq]
  · intro a b hab
    rw [changeAt, changeAt, shift_sub, shift_sub, hab]
    ring

end Langlands.Endoscopy.Weighted.Facet.Wild
