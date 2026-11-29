import Mathlib.Algebra.Module.Hom
import Mathlib.Algebra.GroupWithZero.Action.Hom
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Logic.Relation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Facet galleries for a finite family of integral functionals

Let `F` be a finite set of additive maps `X → ℤ` on an additive group `X`. An element is
regular when no member of `F` vanishes on it. Any two regular elements are joined by a
finite chain of regular elements in which consecutive members either have the same sign
pattern on `F` or satisfy a facet relation through `μ`. All members of `F` positive at
either endpoint are nonnegative at `μ`. At least one member vanishes at `μ`, all members
vanishing there are pairwise proportional, and the endpoints have opposite signs on
those members. If `F` is closed under negation, `μ` lies in both closed sign chambers
and the members vanishing at `μ` are exactly the ones whose signs differ.

The proof follows a generic segment. The target is first perturbed inside its sign class
so that no two non-proportional members of `F` vanish at the same point of the segment;
then the first wall crossed by the segment gives one step, and the number of members of
`F` on which the current point and the target disagree decreases.
-/

namespace Langlands.Aubert.General.RepresentedParabolic.ParabolicGallery

variable {X : Type*} [AddCommGroup X]

/-- No member of `F` vanishes at `x`. -/
def IsRegular (F : Finset (X →+ ℤ)) (x : X) : Prop :=
  ∀ f ∈ F, f x ≠ 0

/-- `x` and `y` have the same sign pattern on `F`. -/
def SamePattern (F : Finset (X →+ ℤ)) (x y : X) : Prop :=
  ∀ f ∈ F, 0 < f x ↔ 0 < f y

/-- A facet relation through `μ` from `x` to `y`. Each member of `F` positive at either
endpoint is nonnegative at `μ`. Some member vanishes at `μ`, and the members vanishing
there are proportional in the normalization at `x`. For each of them, positivity at `x`
is equivalent to negativity at `y`. For regular endpoints and `F` closed under negation,
these conditions put `μ` in both closed sign chambers, with opposite endpoint signs
exactly on the vanishing members. -/
structure IsFacetStep (F : Finset (X →+ ℤ)) (x y μ : X) : Prop where
  nonneg_of_pos_left : ∀ f ∈ F, 0 < f x → 0 ≤ f μ
  nonneg_of_pos_right : ∀ f ∈ F, 0 < f y → 0 ≤ f μ
  exists_zero : ∃ f ∈ F, f μ = 0
  proportional : ∀ f ∈ F, ∀ g ∈ F, f μ = 0 → g μ = 0 → f x • g = g x • f
  opposite : ∀ f ∈ F, f μ = 0 → (0 < f x ↔ f y < 0)

/-- Two regular elements with the same sign pattern or related by a facet step. -/
def GalleryStep (F : Finset (X →+ ℤ)) (x y : X) : Prop :=
  IsRegular F x ∧ IsRegular F y ∧ (SamePattern F x y ∨ ∃ μ, IsFacetStep F x y μ)

/-- The members of `F` on which `x` and `y` have different signs. -/
def disagreement (F : Finset (X →+ ℤ)) (x y : X) : Finset (X →+ ℤ) :=
  by classical exact F.filter (fun f => ¬ (0 < f x ↔ 0 < f y))

/-- Genericity of the pair `(x, y)`: two members of `F` whose values at `x` and `y` form
a singular matrix are proportional (in the normalization at `x`). -/
def IsGenericPair (F : Finset (X →+ ℤ)) (x y : X) : Prop :=
  ∀ f ∈ F, ∀ g ∈ F, f x * g y = g x * f y → f x • g = g x • f

section Arithmetic

/-- A large multiple dominates a bounded perturbation, keeping the sign. -/
theorem pos_iff_of_abs_lt {a b N : ℤ} (ha : a ≠ 0) (hb : |b| < N) :
    (0 < N * a + b ↔ 0 < a) ∧ N * a + b ≠ 0 := by
  have hN : 0 < N := lt_of_le_of_lt (abs_nonneg b) hb
  obtain ⟨hb1, hb2⟩ := abs_lt.mp hb
  rcases lt_or_gt_of_ne ha with h | h
  · have : N * a ≤ -N := by nlinarith
    refine ⟨⟨fun h' => by linarith, fun h' => by linarith⟩, by linarith⟩
  · have : N ≤ N * a := by nlinarith
    refine ⟨⟨fun _ => h, fun _ => by linarith⟩, by linarith⟩

/-- For two integers of opposite signs, `|v| u + |u| v = 0`. -/
theorem abs_mul_add_abs_mul_eq_zero {u v : ℤ} (h : ¬ (0 < u ↔ 0 < v)) (hu : u ≠ 0)
    (hv : v ≠ 0) : |v| * u + |u| * v = 0 := by
  rcases lt_or_gt_of_ne hu with hu' | hu' <;> rcases lt_or_gt_of_ne hv with hv' | hv'
  · exact absurd (iff_of_false (by omega) (by omega)) h
  · rw [abs_of_pos hv', abs_of_neg hu']; ring
  · rw [abs_of_neg hv', abs_of_pos hu']; ring
  · exact absurd (iff_of_true hu' hv') h

/-- The sign of a product of nonzero integers. -/
theorem mul_pos_iff_of_ne {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) : 0 < a * b ↔ (0 < a ↔ 0 < b) := by
  rcases lt_or_gt_of_ne ha with ha' | ha' <;> rcases lt_or_gt_of_ne hb with hb' | hb'
  · exact iff_of_true (mul_pos_of_neg_of_neg ha' hb') (iff_of_false (by omega) (by omega))
  · exact iff_of_false (by nlinarith) (fun h => by have := h.mpr hb'; omega)
  · exact iff_of_false (by nlinarith) (fun h => by have := h.mp ha'; omega)
  · exact iff_of_true (mul_pos ha' hb') (iff_of_true ha' hb')

end Arithmetic

/-- A bound on finitely many integers. -/
theorem exists_bound {ι : Type*} (s : Finset ι) (v : ι → ℤ) :
    ∃ N : ℤ, 0 < N ∧ ∀ i ∈ s, |v i| < N := by
  refine ⟨1 + ∑ i ∈ s, |v i|, ?_, fun i hi => ?_⟩
  · have := Finset.sum_nonneg (fun i (_ : i ∈ s) => abs_nonneg (v i))
    linarith
  · have := Finset.single_le_sum (fun j (_ : j ∈ s) => abs_nonneg (v j)) hi
    linarith

/-- Finitely many nonzero functionals do not vanish simultaneously everywhere: some element
avoids all their kernels. -/
theorem exists_forall_ne_zero (H : Finset (X →+ ℤ)) (hH : ∀ h ∈ H, h ≠ 0) :
    ∃ δ : X, ∀ h ∈ H, h δ ≠ 0 := by
  classical
  induction H using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert h0 H _ ih =>
    obtain ⟨δ0, hδ0⟩ := ih (fun h hh => hH h (Finset.mem_insert_of_mem hh))
    have h0ne : h0 ≠ 0 := hH h0 (Finset.mem_insert_self _ _)
    by_cases hz : h0 δ0 = 0
    · obtain ⟨z, hzne⟩ : ∃ z, h0 z ≠ 0 := by
        by_contra hc
        exact h0ne (AddMonoidHom.ext fun z => by_contra fun hz => hc ⟨z, hz⟩)
      obtain ⟨N, -, hN⟩ := exists_bound H (fun h => h z)
      refine ⟨N • δ0 + z, fun h hh => ?_⟩
      rcases Finset.mem_insert.mp hh with rfl | hh
      · simpa [map_add, map_zsmul, hz] using hzne
      · have := (pos_iff_of_abs_lt (hδ0 h hh) (hN h hh)).2
        simpa [map_add, map_zsmul, smul_eq_mul] using this
    · refine ⟨δ0, fun h hh => ?_⟩
      rcases Finset.mem_insert.mp hh with rfl | hh
      exacts [hz, hδ0 h hh]

/-- Proportionality at one point where `f` does not vanish gives proportionality at every
point. -/
theorem smul_eq_smul_of_smul_eq_smul {f g : X →+ ℤ} {x : X} (hfx : f x ≠ 0)
    (h : f x • g = g x • f) (z : X) : f z • g = g z • f := by
  have hw : ∀ w, f x * g w = g x * f w := fun w => by
    simpa [smul_eq_mul] using congrArg (fun φ : X →+ ℤ => φ w) h
  ext w
  simp only [AddMonoidHom.smul_apply, smul_eq_mul]
  apply mul_left_cancel₀ hfx
  calc f x * (f z * g w) = f z * (f x * g w) := by ring
    _ = f z * (g x * f w) := by rw [hw w]
    _ = (g x * f z) * f w := by ring
    _ = (f x * g z) * f w := by rw [hw z]
    _ = f x * (g z * f w) := by ring

section Step

variable {F : Finset (X →+ ℤ)}

theorem mem_disagreement {x y : X} {f : X →+ ℤ} :
    f ∈ disagreement F x y ↔ f ∈ F ∧ ¬ (0 < f x ↔ 0 < f y) := by
  classical
  unfold disagreement
  convert Finset.mem_filter

theorem samePattern_of_disagreement_eq_empty {x y : X} (h : disagreement F x y = ∅) :
    SamePattern F x y := by
  intro f hf
  by_contra hc
  have : f ∈ disagreement F x y := mem_disagreement.mpr ⟨hf, hc⟩
  rw [h] at this
  simp at this

/-- One wall crossing along a generic segment from `x` towards `y`. -/
theorem exists_facetStep (x y : X) (hx : IsRegular F x) (hy : IsRegular F y)
    (hgen : IsGenericPair F x y) (hD : (disagreement F x y).Nonempty) :
    ∃ μ y₁ : X, IsFacetStep F x y₁ μ ∧ IsRegular F y₁ ∧ IsGenericPair F y₁ y ∧
      (disagreement F y₁ y).card < (disagreement F x y).card := by
  classical
  -- The first crossing time, `|f x| / (|f x| + |f y|)`, is minimized.
  obtain ⟨f₀, hf₀D, hmin⟩ := Finset.exists_min_image (disagreement F x y)
    (fun f => ((|f x| : ℤ) : ℚ) / ((|f x| : ℤ) + (|f y| : ℤ) : ℚ)) hD
  obtain ⟨hf₀, hf₀dis⟩ := mem_disagreement.mp hf₀D
  set a : ℤ := |f₀ y| with ha_def
  set b : ℤ := |f₀ x| with hb_def
  have ha : 0 < a := abs_pos.mpr (hy f₀ hf₀)
  have hb : 0 < b := abs_pos.mpr (hx f₀ hf₀)
  set μ : X := a • x + b • y with hμ_def
  have hfμ : ∀ f : X →+ ℤ, f μ = a * f x + b * f y := fun f => by
    simp [hμ_def, map_add, map_zsmul]
  obtain ⟨K, hK, hKF⟩ := exists_bound F (fun f => f y)
  set y₁ : X := K • μ + y with hy₁_def
  have hfy₁ : ∀ f : X →+ ℤ, f y₁ = K * f μ + f y := fun f => by
    simp [hy₁_def, map_add, map_zsmul]
  -- Minimality, rewritten without division.
  have hcross : ∀ f ∈ disagreement F x y, b * |f y| ≤ |f x| * a := by
    intro f hfD
    obtain ⟨hf, -⟩ := mem_disagreement.mp hfD
    have h1 := hmin f hfD
    have hpos₀ : (0 : ℚ) < ((|f₀ x| : ℤ) : ℚ) + ((|f₀ y| : ℤ) : ℚ) := by
      have : (0 : ℚ) < ((|f₀ x| : ℤ) : ℚ) := by exact_mod_cast hb
      positivity
    have hpos : (0 : ℚ) < ((|f x| : ℤ) : ℚ) + ((|f y| : ℤ) : ℚ) := by
      have : (0 : ℚ) < ((|f x| : ℤ) : ℚ) := by exact_mod_cast abs_pos.mpr (hx f hf)
      positivity
    rw [div_le_div_iff₀ hpos₀ hpos] at h1
    simp only [← ha_def, ← hb_def] at h1
    have h2 : ((b * |f y| : ℤ) : ℚ) ≤ ((|f x| * a : ℤ) : ℚ) := by
      rw [Int.cast_mul, Int.cast_mul]
      nlinarith [h1]
    exact_mod_cast h2
  -- Values on `μ`.
  have hnonneg : ∀ f ∈ F, 0 < f x → 0 ≤ f μ := by
    intro f hf hfx
    rw [hfμ]
    rcases lt_or_gt_of_ne (hy f hf) with hfy | hfy
    · have hfD : f ∈ disagreement F x y :=
        mem_disagreement.mpr ⟨hf, fun h => absurd (h.mp hfx) (by omega)⟩
      have h := hcross f hfD
      rw [abs_of_neg hfy, abs_of_pos hfx] at h
      nlinarith
    · positivity
  have hnonpos : ∀ f ∈ F, f x < 0 → f μ ≤ 0 := by
    intro f hf hfx
    rw [hfμ]
    rcases lt_or_gt_of_ne (hy f hf) with hfy | hfy
    · nlinarith
    · have hfD : f ∈ disagreement F x y :=
        mem_disagreement.mpr ⟨hf, fun h => absurd (h.mpr hfy) (by omega)⟩
      have h := hcross f hfD
      rw [abs_of_pos hfy, abs_of_neg hfx] at h
      nlinarith
  have hf₀μ : f₀ μ = 0 := by
    rw [hfμ, ha_def, hb_def]
    exact abs_mul_add_abs_mul_eq_zero hf₀dis (hx f₀ hf₀) (hy f₀ hf₀)
  -- On the wall, `x` and `y` have opposite signs.
  have hopp : ∀ f ∈ F, f μ = 0 → (0 < f x ↔ f y < 0) := by
    intro f hf h0
    rw [hfμ] at h0
    have hfx := hx f hf
    have hfy := hy f hf
    constructor
    · intro h; nlinarith
    · intro h
      rcases lt_or_gt_of_ne hfx with h' | h'
      · nlinarith
      · exact h'
  -- Away from the wall, `y₁` has the sign of `μ`.
  have hsign : ∀ f ∈ F, f μ ≠ 0 → (0 < f y₁ ↔ 0 < f μ) ∧ f y₁ ≠ 0 := by
    intro f hf h0
    rw [hfy₁]
    exact pos_iff_of_abs_lt h0 (hKF f hf)
  have hreg : IsRegular F y₁ := by
    intro f hf
    by_cases h0 : f μ = 0
    · rw [hfy₁, h0, mul_zero, zero_add]; exact hy f hf
    · exact (hsign f hf h0).2
  refine ⟨μ, y₁, ⟨hnonneg, ?_, ⟨f₀, hf₀, hf₀μ⟩, ?_, ?_⟩, hreg, ?_, ?_⟩
  · intro f hf hfy₁
    by_cases h0 : f μ = 0
    · exact h0.ge
    · exact ((hsign f hf h0).1.mp hfy₁).le
  · intro f hf g hg hfμ0 hgμ0
    apply hgen f hf g hg
    rw [hfμ] at hfμ0 hgμ0
    have : b * (f x * g y - g x * f y) = 0 := by
      linear_combination (f x) * hgμ0 - (g x) * hfμ0
    have hb0 : b ≠ 0 := hb.ne'
    have := (mul_eq_zero.mp this).resolve_left hb0
    linarith
  · intro f hf h0
    rw [hfy₁, h0, mul_zero, zero_add]
    exact hopp f hf h0
  · -- Genericity is inherited along the segment.
    intro f hf g hg h
    have hexp : ∀ φ : X →+ ℤ, φ y₁ = K * a * φ x + (K * b + 1) * φ y := fun φ => by
      rw [hfy₁, hfμ]; ring
    rw [hexp f, hexp g] at h
    have hKa : K * a ≠ 0 := mul_ne_zero hK.ne' ha.ne'
    have h' : K * a * (f x * g y - g x * f y) = 0 := by linear_combination h
    have hdet : f x * g y = g x * f y := by
      have := (mul_eq_zero.mp h').resolve_left hKa
      linarith
    exact smul_eq_smul_of_smul_eq_smul (hx f hf) (hgen f hf g hg hdet) y₁
  · -- The disagreement set strictly shrinks.
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨f₀, hf₀D, ?_⟩
    · intro f hfD
      obtain ⟨hf, hdis⟩ := mem_disagreement.mp hfD
      have h0 : f μ ≠ 0 := by
        intro h0
        apply hdis
        rw [hfy₁, h0, mul_zero, zero_add]
      have hs := (hsign f hf h0).1
      refine mem_disagreement.mpr ⟨hf, fun h => ?_⟩
      have hfx := hx f hf
      have hfy := hy f hf
      apply hdis
      rw [hs]
      rcases lt_or_gt_of_ne hfx with hx' | hx'
      · have := hnonpos f hf hx'
        have hfy' : f y < 0 := by
          by_contra hc
          exact absurd (h.mpr (lt_of_le_of_ne (not_lt.mp hc) (Ne.symm hfy))) (by omega)
        constructor
        · intro h1; omega
        · intro h1; omega
      · have := hnonneg f hf hx'
        have hfy' : 0 < f y := h.mp hx'
        constructor
        · intro _; exact hfy'
        · intro _
          rcases lt_or_eq_of_le this with h1 | h1
          · exact h1
          · exact absurd h1.symm h0
    · intro hmem
      obtain ⟨-, hdis⟩ := mem_disagreement.mp hmem
      apply hdis
      rw [hfy₁, hf₀μ, mul_zero, zero_add]

/-- Along a generic segment, a regular point is joined to the target by a gallery. -/
theorem reflTransGen_of_isGenericPair (y : X) (hy : IsRegular F y) :
    ∀ (n : ℕ) (x : X), (disagreement F x y).card = n → IsRegular F x →
      IsGenericPair F x y → Relation.ReflTransGen (GalleryStep F) x y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro x hn hx hgen
    classical
    by_cases hD : (disagreement F x y).Nonempty
    · obtain ⟨μ, y₁, hstep, hreg, hgen₁, hlt⟩ := exists_facetStep x y hx hy hgen hD
      exact Relation.ReflTransGen.head ⟨hx, hreg, Or.inr ⟨μ, hstep⟩⟩
        (ih _ (hn ▸ hlt) y₁ rfl hreg hgen₁)
    · rw [Finset.not_nonempty_iff_eq_empty] at hD
      exact Relation.ReflTransGen.single
        ⟨hx, hy, Or.inl (samePattern_of_disagreement_eq_empty hD)⟩

end Step

/-- **Facet galleries.** Any two regular elements are joined by a finite chain of regular
elements, consecutive members of which have the same sign pattern or are separated by a
single wall with pairwise proportional vanishing functionals. -/
theorem reflTransGen_galleryStep (F : Finset (X →+ ℤ)) (x y : X) (hx : IsRegular F x)
    (hy : IsRegular F y) : Relation.ReflTransGen (GalleryStep F) x y := by
  classical
  -- The non-proportional pairs, normalized at `x`.
  let H : Finset (X →+ ℤ) :=
    ((F ×ˢ F).image (fun q => q.1 x • q.2 - q.2 x • q.1)).filter (· ≠ 0)
  obtain ⟨δ, hδ⟩ := exists_forall_ne_zero H (fun h hh => (Finset.mem_filter.mp hh).2)
  obtain ⟨N, hN, hNF⟩ := exists_bound (F ∪ H) (fun h => h δ)
  let y' : X := N • y + δ
  have hy'val : ∀ φ : X →+ ℤ, φ y' = N * φ y + φ δ := fun φ => by
    simp [y', map_add, map_zsmul]
  have hy'F : ∀ f ∈ F, (0 < f y' ↔ 0 < f y) ∧ f y' ≠ 0 := fun f hf => by
    rw [hy'val]
    exact pos_iff_of_abs_lt (hy f hf) (hNF f (Finset.mem_union_left _ hf))
  have hy'reg : IsRegular F y' := fun f hf => (hy'F f hf).2
  have hgen : IsGenericPair F x y' := by
    intro f hf g hg h
    by_contra hne
    have hne' : f x • g - g x • f ≠ 0 := sub_ne_zero.mpr hne
    have hmem : f x • g - g x • f ∈ H :=
      Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(f, g), Finset.mem_product.mpr ⟨hf, hg⟩,
        rfl⟩, hne'⟩
    have hzero : (f x • g - g x • f) y' = 0 := by
      simp only [AddMonoidHom.sub_apply, AddMonoidHom.smul_apply, smul_eq_mul]
      linarith
    rw [hy'val] at hzero
    by_cases hy0 : (f x • g - g x • f) y = 0
    · rw [hy0, mul_zero, zero_add] at hzero
      exact hδ _ hmem hzero
    · exact (pos_iff_of_abs_lt hy0 (hNF _ (Finset.mem_union_right _ hmem))).2 hzero
  have hwalk := reflTransGen_of_isGenericPair y' hy'reg _ x rfl hx hgen
  exact hwalk.tail ⟨hy'reg, hy, Or.inl (fun f hf => (hy'F f hf).1)⟩

/-- **Chambers adjacent to a wall.** Suppose `F` is closed under negation and the
regular endpoints `x` and `y` are related by a facet step through `μ`. If `μ` is in
the closure of the sign chamber of a regular `z` (members of `F` nonnegative at `z`
are nonnegative at `μ`), then `z` has the sign pattern of `x` or of `y`. -/
theorem samePattern_or_of_isFacetStep {F : Finset (X →+ ℤ)} (hneg : ∀ g ∈ F, -g ∈ F)
    {x y z μ : X} (hx : IsRegular F x) (hy : IsRegular F y) (hz : IsRegular F z)
    (hstep : IsFacetStep F x y μ) (hzμ : ∀ g ∈ F, 0 ≤ g z → 0 ≤ g μ) :
    SamePattern F z x ∨ SamePattern F z y := by
  obtain ⟨f₀, hf₀, hf₀μ⟩ := hstep.exists_zero
  -- Off the wall, `z`, `x` and `y` all have the sign of `μ`.
  have hoff : ∀ g ∈ F, 0 < g μ → 0 < g z ∧ 0 < g x ∧ 0 < g y := by
    intro g hg hgμ
    have key : ∀ w : X, IsRegular F w → (∀ h ∈ F, 0 < h w → 0 ≤ h μ) → 0 < g w := by
      intro w hw hwμ
      rcases lt_or_gt_of_ne (hw g hg) with h | h
      · have := hwμ (-g) (hneg g hg) (by simpa using h)
        simp only [AddMonoidHom.neg_apply, Left.nonneg_neg_iff] at this
        omega
      · exact h
    exact ⟨key z hz fun h hh hpos => hzμ h hh hpos.le, key x hx hstep.nonneg_of_pos_left,
      key y hy hstep.nonneg_of_pos_right⟩
  have hoff' : ∀ g ∈ F, g μ ≠ 0 → ((0 < g z ↔ 0 < g x) ∧ (0 < g z ↔ 0 < g y)) := by
    intro g hg hgμ
    rcases lt_or_gt_of_ne hgμ with h | h
    · have := hoff (-g) (hneg g hg) (by simpa using h)
      simp only [AddMonoidHom.neg_apply, Left.neg_pos_iff] at this
      refine ⟨⟨fun h1 => by omega, fun h1 => by omega⟩, ⟨fun h1 => by omega, fun h1 => by omega⟩⟩
    · have := hoff g hg h
      exact ⟨iff_of_true this.1 this.2.1, iff_of_true this.1 this.2.2⟩
  -- On the wall, signs are proportional to that of `f₀`.
  have hon : ∀ g ∈ F, g μ = 0 → g x * f₀ z = f₀ x * g z := by
    intro g hg hgμ
    have h := hstep.proportional f₀ hf₀ g hg hf₀μ hgμ
    have := congrArg (fun φ : X →+ ℤ => φ z) h
    simp only [AddMonoidHom.smul_apply, smul_eq_mul] at this
    linarith
  have hxf := hx f₀ hf₀
  have hzf := hz f₀ hf₀
  have hwall : ∀ g ∈ F, g μ = 0 →
      ((0 < g x ↔ 0 < f₀ z) ↔ (0 < f₀ x ↔ 0 < g z)) := by
    intro g hg hgμ
    have h := hon g hg hgμ
    rw [← mul_pos_iff_of_ne (hx g hg) hzf, ← mul_pos_iff_of_ne hxf (hz g hg), h]
  by_cases hsame : (0 < f₀ z ↔ 0 < f₀ x)
  · left
    intro g hg
    by_cases hgμ : g μ = 0
    · have := hwall g hg hgμ
      tauto
    · exact (hoff' g hg hgμ).1
  · right
    intro g hg
    by_cases hgμ : g μ = 0
    · have := hwall g hg hgμ
      have hopp := hstep.opposite g hg hgμ
      have hgy : g y < 0 ↔ ¬ 0 < g y := by
        have := hy g hg
        omega
      tauto
    · exact (hoff' g hg hgμ).2

end Langlands.Aubert.General.RepresentedParabolic.ParabolicGallery
