import Langlands.Endoscopy.Weighted.FacetMoveLinks

/-! # Perturbing both positions of an apartment move -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Wild

open Filter _root_.Topology Nonstandard
universe i x y r

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  {p N e : ℕ} {v w v' w' x y : ToralPoint D ℚ} {t s : Transport R k}
  {J K : Option R → Option R → Prop}

/-- Joint perturbation of two positions. Strict comparisons with grid values
persist. Equalities persist on every link in the indicated direction. -/
structure Adjustment (R : Set D.I) (p e : ℕ) (v w v' w' : ToralPoint D ℚ) : Prop where
  near : ∀ a b : Option R, CutClosure e (coordShift v' a - coordShift w' b)
    (coordShift v a - coordShift w b)
  matchOn : ∀ I : Option R → Option R → Prop, Link p v w I →
    ∀ a b, I a b → coordShift (v - v') a = coordShift (w - w') b

theorem Adjustment.congr (h : Adjustment R p e v w v' w')
    (hx : ∀ a : R, x (D.datum.root a) = v' (D.datum.root a))
    (hy : ∀ b : R, y (D.datum.root b) = w' (D.datum.root b)) :
    Adjustment R p e v w x y := by
  constructor
  · intro a b
    have ha : coordShift x a = coordShift v' a := by cases a <;> simp [coordShift, hx]
    have hb : coordShift y b = coordShift w' b := by cases b <;> simp [coordShift, hy]
    rw [ha, hb]
    exact h.near a b
  · intro I hi a b hab
    have ha : coordShift (v - x) a = coordShift (v - v') a := by
      cases a <;> simp [coordShift, hx]
    have hb : coordShift (w - y) b = coordShift (w - w') b := by
      cases b <;> simp [coordShift, hy]
    rw [ha, hb]
    exact h.matchOn I hi a b hab

open private small_inv shift_sub from Langlands.Endoscopy.Weighted.FacetWildNearby
open private cutClosure_near from Langlands.Endoscopy.Weighted.FacetNearbyProof

private theorem eventually_adjust (he : 0 < e)
    (h : ∀ I : Option R → Option R → Prop, Link p v w I →
      ∀ a b, I a b → coordShift x a = coordShift y b) :
    ∀ᶠ δ in 𝓝 (0 : ℚ), Adjustment R p e v w (v - δ • x) (w - δ • y) := by
  have hn : ∀ᶠ δ in 𝓝 (0 : ℚ), ∀ a b : Option R,
      CutClosure e (coordShift (v - δ • x) a - coordShift (w - δ • y) b)
        (coordShift v a - coordShift w b) := by
    apply eventually_all.mpr
    intro a
    apply eventually_all.mpr
    intro b
    filter_upwards [cutClosure_near he (coordShift v a - coordShift w b)
      (coordShift y b - coordShift x a)] with δ hδ
    rw [shift_sub, shift_sub]
    convert hδ using 1
    ring
  filter_upwards [hn] with δ hδ
  refine ⟨hδ, fun I hi a b hab => ?_⟩
  rw [sub_sub_cancel, sub_sub_cancel]
  have eq (u : ToralPoint D ℚ) (j : Option R) :
      coordShift (δ • u) j = δ * coordShift u j := by cases j <;> simp [coordShift]
  rw [eq, eq, h I hi a b hab]

private theorem tame_step (hp : p.Prime) {m : ℕ} (hpm : ¬ p ∣ m + 1)
    (hv : t.Position v) (hx : ∀ τ (a : R), x (D.datum.root (t.index τ a)) = x (D.datum.root a))
    (ht : ∀ a : R, ¬ p ∣ (v (D.datum.root a) - x (D.datum.root a)).den)
    (hm : ∀ a : R, (x (D.datum.root a)).den ∣ m) :
    let u := v - ((m + 1 : ℕ) : ℚ)⁻¹ • x
    t.Position u ∧ ∀ a : R, ¬ p ∣ (u (D.datum.root a)).den := by
  refine ⟨fun τ a => ?_, fun a => ?_⟩
  · simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, hx]
    linarith [hv τ a]
  · have hg : OnGrid m (x (D.datum.root a)) :=
      (show OnGrid (x (D.datum.root a)).den (x (D.datum.root a)) from
        ⟨_, Rat.mul_den_eq_num _⟩).mono (hm a)
    obtain ⟨z, hz⟩ := hg
    have hz' : ¬ p ∣ (z : ℚ).den := by simpa using hp.not_dvd_one
    have hd := primeDen_add hp (ht a) (primeDen_mul hp (primeDen_inv_nat hpm) hz')
    have heq : (v - ((m + 1 : ℕ) : ℚ)⁻¹ • x) (D.datum.root a) =
        v (D.datum.root a) - x (D.datum.root a) + ((m + 1 : ℕ) : ℚ)⁻¹ * z := by
      rw [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, ← hz]
      push_cast
      field_simp
      ring
    rwa [heq]

/-- Move both ends to tame root values using the same small parameter. -/
theorem nearby_pair (hp : WaldspurgerGood N p) (hr : Module.finrank ℤ D.X ≤ N)
    (he : 0 < e) (hv : t.Position v) (hw : s.Position w)
    (ht : ∀ τ a, ¬ p ∣ (t.shift τ a).den) (hs : ∀ τ a, ¬ p ∣ (s.shift τ a).den)
    (h : Link p v w J) (h' : Link p w v K) :
    ∃ v' w', t.Position v' ∧ s.Position w' ∧
      (∀ a : R, ¬ p ∣ (v' (D.datum.root a)).den) ∧ (∀ a : R, ¬ p ∣ (w' (D.datum.root a)).den) ∧
      Adjustment R p e v w v' w' ∧ Adjustment R p e w v w' v' := by
  classical
  obtain ⟨x, y, hx, hy, hx0, hxy, hyx⟩ := aligned hp hr h h'
  let := Fintype.ofFinite R
  let den (u : ToralPoint D ℚ) := ∏ a : R, (u (D.datum.root a)).den
  have hd (u : ToralPoint D ℚ) : 0 < den u := Finset.prod_pos fun _ _ => Rat.den_pos _
  obtain ⟨m, hm, hpm, h₁, h₂⟩ := small_inv hp.1 (mul_pos (hd x) (hd y))
    ((eventually_adjust he hxy).and (eventually_adjust he hyx))
  have hi (τ : TameOperator k) (a : R) : x (D.datum.root (t.index τ a)) = x (D.datum.root a) :=
    (hx0 _ (Link.index hp.1 hv ht τ) (some a) _ rfl).symm
  obtain ⟨hv', htv⟩ := tame_step hp.1 hpm hv hi hx fun a =>
    (show (x (D.datum.root a)).den ∣ den x from Finset.dvd_prod_of_mem _ (Finset.mem_univ a)).trans
      ((dvd_mul_right _ _).trans hm)
  obtain ⟨hw', htw⟩ := tame_step hp.1 hpm hw (hy.index hp.1 hw hs) hy.tame fun a =>
    (show (y (D.datum.root a)).den ∣ den y from Finset.dvd_prod_of_mem _ (Finset.mem_univ a)).trans
      ((dvd_mul_left _ _).trans hm)
  exact ⟨_, _, hv', hw', htv, htw, h₁, h₂⟩

end Langlands.Endoscopy.Weighted.Facet.Wild
