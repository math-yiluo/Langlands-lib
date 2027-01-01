import Langlands.Endoscopy.Weighted.FacetBernsteinHeight
import Langlands.Endoscopy.Weighted.FacetHeckeLength
import Langlands.Endoscopy.Weighted.FacetSplitFlat

/-! # Motions fixing a wall pointwise -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Transport

open Nonstandard
open scoped RealInnerProductSpace

universe i x y r w
variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k]
  {t : Transport R k} {v₀ c₀ p q z : ToralPoint D ℚ} {H : Set (ToralPoint D ℚ)}
  {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D}

private theorem real_inj : Function.Injective (realCocharacter (D := D)) := by
  intro x y h
  ext χ
  have he : (x χ : ℝ) = (y χ : ℝ) := by rw [← realCocharacter_ratMap, ← realCocharacter_ratMap, h]
  exact_mod_cast he

private theorem real_sub (x y : ToralPoint D ℚ) :
    realCocharacter (x - y) = realCocharacter x - realCocharacter y := by
  apply realCocharacters_ext
  intro χ
  simp only [LinearMap.sub_apply, realCocharacter_ratMap, Rat.cast_sub]

private theorem real_smul (s : ℚ) (x : ToralPoint D ℚ) :
    realCocharacter (s • x) = (s : ℝ) • realCocharacter x := by
  apply realCocharacters_ext
  intro χ
  simp only [LinearMap.smul_apply, realCocharacter_ratMap, smul_eq_mul, Rat.cast_mul]

private theorem norm_toral (he : t.Invariant e) {w : D.X ≃ₗ[ℤ] D.X}
    (hw : w ∈ leviWeyl D R) (p : ToralPoint D ℚ) :
    ‖e.symm (realCocharacter (toralMotion w p))‖ = ‖e.symm (realCocharacter p)‖ := by
  have h := he.weyl w hw (e.symm (realCocharacter p))
  rw [e.apply_symm_apply] at h
  refine Eq.trans ?_ h
  congr 2
  apply realCocharacters_ext
  intro χ
  change realCocharacter (toralMotion w p) (ratMap D.X χ) =
    realCocharacter p ((w.baseChange ℤ ℚ _ _).symm (ratMap D.X χ))
  have hc : (w.baseChange ℤ ℚ _ _).symm (ratMap D.X χ) = ratMap D.X (w.symm χ) := by
    rfl
  rw [hc, realCocharacter_ratMap, realCocharacter_ratMap, toralMotion_apply]

private theorem preserves_norm (he : t.Invariant e) {n : Equiv.Perm (ToralPoint D ℚ)}
    (hn : n ∈ t.iwahoriWeyl v₀) : ∀ x y, t.Position x → t.Position y →
      ‖e.symm (realCocharacter (n x - n y))‖ = ‖e.symm (realCocharacter (x - y))‖ := by
  induction hn using Subgroup.closure_induction with
  | mem n hn =>
    obtain ⟨_, w, hw, l, _, h⟩ := hn
    intro x y hx hy
    rw [h x hx, h y hy, weylMotion_apply, weylMotion_apply, add_sub_add_right_eq_sub,
      add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right]
    exact norm_toral he hw.1 _
  | one => exact fun _ _ _ _ => rfl
  | mul a b _ hb ha' hb' =>
    intro x y hx hy
    exact (ha' _ _ (position_iwahoriWeyl (⟨b, hb⟩ : t.iwahoriWeyl v₀) hx)
      (position_iwahoriWeyl (⟨b, hb⟩ : t.iwahoriWeyl v₀) hy)).trans (hb' _ _ hx hy)
  | inv a ha ih =>
    intro x y hx hy
    have h := ih _ _ (position_iwahoriWeyl (⟨a, ha⟩ : t.iwahoriWeyl v₀)⁻¹ hx)
      (position_iwahoriWeyl (⟨a, ha⟩ : t.iwahoriWeyl v₀)⁻¹ hy)
    change ‖e.symm (realCocharacter (a (a.symm x) - a (a.symm y)))‖ = _ at h
    rw [a.apply_symm_apply, a.apply_symm_apply] at h
    exact h.symm

private theorem opposite_coefficients {X Y : V} {a b : ℝ} (hne : X ≠ Y) (h : ‖X‖ = ‖Y‖)
    (h' : ‖X - (b • X - a • Y)‖ = ‖Y - (b • X - a • Y)‖) : a + b = 0 := by
  have hh := congrArg (fun r : ℝ => r ^ 2) h'
  rw [norm_sub_sq_real, norm_sub_sq_real Y, inner_sub_right, inner_sub_right,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm X Y, h] at hh
  have hxy : (a + b) * ‖X - Y‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, h]
    linarith only [hh]
  exact (mul_eq_zero.mp hxy).resolve_right (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))

private theorem root_eq_neg_of_moved (he : t.Invariant e) (n : t.iwahoriWeyl v₀)
    {a : R} {b : ℚ} (hv : z ∈ t.rootLevel a b) (hf : ∀ u ∈ t.rootLevel a b, n.val u = u)
    (hp : t.Position p) (hn : n.val p ≠ p) :
    n.val p (D.datum.root a) + p (D.datum.root a) = 2 * b := by
  let A := p (D.datum.root a) - b
  let B := n.val p (D.datum.root a) - b
  let d := B • (p - z) - A • (n.val p - z)
  have hq := position_iwahoriWeyl n hp
  have hzd : z + d ∈ t.rootLevel a b := by
    constructor
    · intro τ j
      simp only [d, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [eq_sub_of_add_eq (hp τ j), eq_sub_of_add_eq (hq τ j), eq_sub_of_add_eq (hv.1 τ j)]
      ring
    · simp only [d, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        smul_eq_mul, hv.2, A, B]
      ring
  have he₁ := preserves_norm he n.property p z hp hv.1
  have he₂ := preserves_norm he n.property p (z + d) hp hzd.1
  rw [hf _ hv] at he₁
  rw [hf _ hzd, ← sub_sub, ← sub_sub, real_sub _ d, real_sub _ d, map_sub, map_sub] at he₂
  have hd : e.symm (realCocharacter d) =
      (B : ℝ) • e.symm (realCocharacter (p - z)) - (A : ℝ) • e.symm (realCocharacter (n.val p - z)) := by
    unfold d
    rw [real_sub, real_smul, real_smul, map_sub, map_smul, map_smul]
  rw [hd] at he₂
  have hne : e.symm (realCocharacter (p - z)) ≠ e.symm (realCocharacter (n.val p - z)) :=
    fun h => hn (sub_left_inj.mp (real_inj (e.symm.injective h))).symm
  have hAB : (A : ℝ) + (B : ℝ) = 0 := opposite_coefficients hne he₁.symm he₂.symm
  have h' : A + B = 0 := by exact_mod_cast hAB
  unfold A B at h'
  linarith

private theorem root_eq_neg_of_ne_one (he : t.Invariant e) (n : t.iwahoriWeyl v₀) (hn : n ≠ 1)
    {a : R} {b : ℚ} (hv : z ∈ t.rootLevel a b) (hf : ∀ u ∈ t.rootLevel a b, n.val u = u)
    (hp : t.Position p) : n.val p (D.datum.root a) + p (D.datum.root a) = 2 * b := by
  by_cases h : n.val p = p
  · have hm : ∃ x, t.Position x ∧ n.val x ≠ x := by
      by_contra! h'
      apply hn
      apply Subtype.ext
      apply Equiv.ext
      intro x
      by_cases hx : t.Position x
      · exact h' x hx
      · exact iwahoriWeyl_fixed_outside n.property x hx
    obtain ⟨x, hx, hnx⟩ := hm
    have hy := hp.affine hx 2
    have hny : n.val (p + (2 : ℚ) • (x - p)) ≠ p + (2 : ℚ) • (x - p) := by
      rw [iwahoriWeyl_affine n hp hx, h]
      exact fun e => hnx (sub_left_inj.mp (smul_right_injective _ (by norm_num : (2 : ℚ) ≠ 0)
        (add_left_cancel e)))
    have he₁ := root_eq_neg_of_moved he n hv hf hx hnx
    have he₂ := root_eq_neg_of_moved he n hv hf hy hny
    rw [iwahoriWeyl_affine n hp hx, h] at he₂
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul] at he₂
    rw [h]
    linarith
  · exact root_eq_neg_of_moved he n hv hf hp h

/-- Every nontrivial motion fixing a wall pointwise exchanges its two sides. -/
theorem separates_of_fixes_wall (he : t.Invariant e) (n : t.iwahoriWeyl v₀) (hn : n ≠ 1)
    (hH : t.IsWall H) (hf : ∀ u ∈ H, n.val u = u) (hp : t.Position p) (hpH : p ∉ H) :
    Separates H p (n.val p) := by
  obtain ⟨a, b, rfl, ⟨v, hv, _⟩, _⟩ := hH
  rw [separates_rootLevel_iff hp (position_iwahoriWeyl n hp)]
  have h := root_eq_neg_of_ne_one he n hn hv hf hp
  have hne : p (D.datum.root a) ≠ b := fun he => hpH ⟨hp, he⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl ⟨hlt, by linarith⟩
  · exact Or.inr ⟨by linarith, hgt⟩

/-- The product of any two nonidentity motions fixing a wall pointwise is trivial. -/
theorem mul_eq_one_of_fixes_wall (he : t.Invariant e) (m n : t.iwahoriWeyl v₀)
    (hm : m ≠ 1) (hn : n ≠ 1) (hH : t.IsWall H) (hfm : ∀ u ∈ H, m.val u = u)
    (hfn : ∀ u ∈ H, n.val u = u) : m * n = 1 := by
  by_contra hmn
  obtain ⟨a, b, rfl, ⟨v, hv, _⟩, p, hp, hpH⟩ := hH
  have hf : ∀ u ∈ t.rootLevel a b, (m * n).val u = u := by
    intro u hu
    change m.val (n.val u) = u
    rw [hfn u hu, hfm u hu]
  have h₁ := root_eq_neg_of_ne_one he m hm hv hfm (position_iwahoriWeyl n hp)
  have h₂ := root_eq_neg_of_ne_one he n hn hv hfn hp
  have h₃ := root_eq_neg_of_ne_one he (m * n) hmn hv hf hp
  change m.val (n.val p) (D.datum.root a) + p (D.datum.root a) = 2 * b at h₃
  exact hpH ⟨hp, by linarith⟩

theorem eq_of_fixes_wall (he : t.Invariant e) (m n : t.iwahoriWeyl v₀)
    (hm : m ≠ 1) (hn : n ≠ 1) (hH : t.IsWall H) (hfm : ∀ u ∈ H, m.val u = u)
    (hfn : ∀ u ∈ H, n.val u = u) : m = n :=
  mul_right_cancel ((mul_eq_one_of_fixes_wall he m n hm hn hH hfm hfn).trans
    (mul_eq_one_of_fixes_wall he n n hn hn hH hfn hfn).symm)

end Langlands.Endoscopy.Weighted.Facet.Transport
