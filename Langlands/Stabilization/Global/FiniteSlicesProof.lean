import Langlands.Stabilization.Global.FiniteSlices
import Langlands.Global.AdelicL2CommonLevel

/-! # Closure under taking products of slices at a finite place -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.Stabilization.Global
open HeckeData

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

namespace HeckeData

local notation "A" => AdelicGroupPoints F G
local notation "Af" => FiniteAdelicGroupPoints F G
local notation "Ai" => InfiniteAdelicGroupPoints F G

variable {D : HeckeData F G} {σ : Symmetries F G} {v : Place F}

@[simp] theorem at_splice (v : Place F) (x y : A) :
    atPlace F G v (splice v x y) = atPlace F G v x := by
  simp only [splice, awayPart, map_mul, map_inv, atPlace_ofPlace_same, inv_mul_cancel, mul_one]

theorem away_splice {w : Place F} (hw : w ≠ v) (x y : A) :
    atPlace F G w (splice v x y) = atPlace F G w y := by
  simp only [splice, awayPart, map_mul, map_inv, atPlace_ofPlace_of_ne F G v w hw,
    inv_one, one_mul]

theorem continuous_splice (v : Place F) : Continuous (fun z : A × A => splice v z.1 z.2) := by
  have h := (continuous_ofPlace F G v).comp (atPlace F G v).continuous
  exact (h.comp continuous_fst).mul ((h.comp continuous_snd).inv.mul continuous_snd)

theorem splice_mul (v : Place F) (x y a b : A) :
    splice v (x * a) (y * b) = splice v x y * splice v a b := by
  apply ext_atPlace F G
  intro w
  by_cases h : w = v
  · subst w; simp only [map_mul, at_splice]
  · simp only [map_mul, away_splice h]

@[simp] theorem splice_same (v : Place F) (x : A) : splice v x x = x := by
  exact mul_inv_cancel_left _ _

private theorem splice_splice (v : Place F) (t y x : A) :
    splice v (splice v t y) (splice v x t) = t := by
  apply ext_atPlace F G
  intro w
  by_cases h : w = v
  · subst w; simp only [at_splice]
  · simp only [away_splice h]

private theorem split_right (v : Place F) (t k x y : A) :
    splice v (t * k) y = splice v t y * splice v k 1 ∧
    splice v x (t * k) = splice v x t * splice v 1 k := by
  simp [← splice_mul]

private theorem split_left (v : Place F) (t k x y : A) :
    splice v (k * t) y = splice v k 1 * splice v t y ∧
    splice v x (k * t) = splice v 1 k * splice v x t := by
  simp [← splice_mul]

private theorem sliceCompact (hd : D.Separated v) {f g : A → ℂ}
    (hf : D.CompactMod f) (hg : D.CompactMod g) (x y : A) :
    D.CompactMod (sliceProduct v f g x y) := by
  obtain ⟨C, hC, hc⟩ := hf
  obtain ⟨J, hJ, hj⟩ := hg
  refine ⟨_, (hC.prod hJ).image (continuous_splice v), ?_⟩
  intro t ht
  obtain ⟨a, ha, z, hz⟩ := hc (splice v t y) (left_ne_zero_of_mul ht)
  obtain ⟨b, hb, w, hw⟩ := hj (splice v x t) (right_ne_zero_of_mul ht)
  refine ⟨_, ⟨(a,b), ⟨ha,hb⟩, rfl⟩, ⟨_, hd.centre z w⟩, ?_⟩
  change splice v a b * splice v z.val w.val = t
  rw [← splice_mul, hz, hw, splice_splice]

private theorem sliceCentral (hd : D.Separated v) (f g : D.symmetric σ) (x y t : A) (z : D.X) :
    sliceProduct v f.val g.val x y (t * z.val) =
      sliceProduct v f.val g.val x y t * ((D.χ z)⁻¹ : ℂˣ).val := by
  let a : D.X := ⟨_, hd.centre z 1⟩
  let b : D.X := ⟨_, hd.centre 1 z⟩
  have hab : a * b = z := by
    apply Subtype.ext
    change splice v z.val 1 * splice v 1 z.val = z.val
    rw [← splice_mul, mul_one, one_mul, splice_same]
  have ht := split_right v t z.val x y
  unfold sliceProduct
  rw [ht.1, ht.2]
  change f.val (splice v t y * a.val) * g.val (splice v x t * b.val) = _
  rw [f.property.1.2.2.1 _ a, g.property.1.2.2.1 _ b, ← hab, map_mul, mul_inv_rev]
  simp only [Units.val_mul]
  ring

private theorem sliceSymmetry (f g : D.symmetric σ) (x y : A) (w : Place F) (t u : A)
    (hu : atPlace F G w u = σ w (atPlace F G w t))
    (ho : ∀ r, r ≠ w → atPlace F G r u = atPlace F G r t) :
    sliceProduct v f.val g.val x y u = sliceProduct v f.val g.val x y t := by
  unfold sliceProduct
  apply congrArg₂ (· * ·)
  · by_cases h : w = v
    · subst w
      apply f.property.2 v
      · simpa only [at_splice] using hu
      · intro r hr; rw [away_splice hr, away_splice hr]
    · unfold splice
      rw [ho v (Ne.symm h)]
  · by_cases h : w = v
    · subst w
      apply congrArg g.val
      apply ext_atPlace F G
      intro r
      by_cases hr : r = v
      · subst r; rw [at_splice, at_splice]
      · rw [away_splice hr, away_splice hr, ho r hr]
    · apply g.property.2 w
      · rw [away_splice h, away_splice h, hu]
      · intro r hr
        by_cases hv : r = v
        · subst r; rw [at_splice, at_splice]
        · rw [away_splice hv, away_splice hv, ho r hr]

private theorem finiteCoordinates (p : FinitePlace F) (r s : Af) :
    ofFinite F G (finite F G (splice (.inr p) (ofFinite F G r) (ofFinite F G s))) =
      splice (.inr p) (ofFinite F G r) (ofFinite F G s) := by
  apply ofFinite_finite_of_atPlace_inl
  intro w
  rw [away_splice (by simp : (Sum.inl w : Place F) ≠ (.inr p)), atPlace_inl_ofFinite]

private theorem spliceCont {Z : Type} [TopologicalSpace Z] (v : Place F)
    (f g : Z → A) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z => splice v (f z) (g z)) := by
  have h := (continuous_splice (G := G) v).comp (hf.prodMk hg)
  exact h

private theorem sliceLevel (p : FinitePlace F) (U V : OpenSubgroup Af) :
    ∃ L : OpenSubgroup Af, ∀ k ∈ L, ∃ r ∈ U, ∃ s ∈ V,
      splice (.inr p) (ofFinite F G k) 1 = ofFinite F G r ∧
      splice (.inr p) 1 (ofFinite F G k) = ofFinite F G s := by
  let R : Af →ₜ* Af :=
    { toFun := fun k => finite F G (splice (.inr p) (ofFinite F G k) 1)
      map_one' := by rw [map_one, splice_same, map_one]
      map_mul' := by
        intro a b
        rw [map_mul, ← map_mul (finite F G), ← splice_mul, one_mul]
      continuous_toFun := by
        have h := spliceCont (.inr p) (ofFinite F G) (fun _ => 1)
          (ofFinite F G).continuous continuous_const
        exact (finite F G).continuous.comp h }
  let S : Af →ₜ* Af :=
    { toFun := fun k => finite F G (splice (.inr p) 1 (ofFinite F G k))
      map_one' := by rw [map_one, splice_same, map_one]
      map_mul' := by
        intro a b
        rw [map_mul, ← map_mul (finite F G), ← splice_mul, one_mul]
      continuous_toFun := by
        have h := spliceCont (.inr p) (fun _ => 1) (ofFinite F G)
          continuous_const (ofFinite F G).continuous
        exact (finite F G).continuous.comp h }
  refine ⟨U.comap R R.continuous ⊓ V.comap S S.continuous, ?_⟩
  intro k hk
  refine ⟨R k, hk.1, S k, hk.2, ?_, ?_⟩
  · change _ = ofFinite F G (finite F G (splice (.inr p) (ofFinite F G k) 1))
    simpa only [map_one] using (finiteCoordinates p k (1 : Af)).symm
  · change _ = ofFinite F G (finite F G (splice (.inr p) 1 (ofFinite F G k)))
    simpa only [map_one] using (finiteCoordinates p (1 : Af) k).symm

private theorem spliceInfinite (p : FinitePlace F) (a : Ai) :
    splice (.inr p) (ofInfinite F G a) 1 = 1 ∧ splice (.inr p) 1 (ofInfinite F G a) = ofInfinite F G a := by
  have ha : atPlace F G (.inr p) (ofInfinite F G a) = 1 := by
    change atFinitePlace F G p _ = _
    rw [atFinitePlace_eq_finite, finite_ofInfinite, map_one]
    rfl
  simp only [splice, awayPart, ha, map_one, inv_one, one_mul]
  trivial

private theorem spliceFiniteInfinite (p : FinitePlace F) (a : Ai) (b : Af) (x y : A) :
    splice (.inr p) (pair F G a b) y = splice (.inr p) (ofFinite F G b) y ∧
    splice (.inr p) x (pair F G a b) =
      pair F G a (finite F G (splice (.inr p) x (ofFinite F G b))) := by
  have hb : pair F G a b = ofInfinite F G a * ofFinite F G b := by
    rw [ofInfinite_eq_pair, ofFinite_eq_pair, pair_mul, mul_one, one_mul]
  have h := split_left (.inr p) (ofFinite F G b) (ofInfinite F G a) x y
  rw [hb, h.1, h.2, (spliceInfinite p a).1, one_mul, (spliceInfinite p a).2]
  refine ⟨rfl, ?_⟩
  have hx : ofFinite F G (finite F G (splice (.inr p) x (ofFinite F G b))) =
      splice (.inr p) x (ofFinite F G b) := by
    apply ofFinite_finite_of_atPlace_inl
    intro w
    rw [away_splice (by simp : (Sum.inl w : Place F) ≠ (.inr p)), atPlace_inl_ofFinite]
  conv_lhs => rw [← hx, ofInfinite_eq_pair, ofFinite_eq_pair, pair_mul, mul_one, one_mul]

private theorem sliceSmooth (p : FinitePlace F) (f g : D.symmetric σ) (x y : A) :
    IsAdelicSmoothFunction F G (sliceProduct (.inr p) f.val g.val x y) := by
  obtain ⟨hf, _, U, hU, hfu⟩ := f.property.1.1
  obtain ⟨hg, hinf, V, hV, hgv⟩ := g.property.1.1
  have h₁ := hf.comp (spliceCont (.inr p) id (fun _ => y) continuous_id continuous_const)
  have h₂ := hg.comp (spliceCont (.inr p) (fun _ => x) id continuous_const continuous_id)
  refine ⟨h₁.mul h₂, ?_, ?_⟩
  · intro b
    have he : functionInfiniteSlice F G (sliceProduct (.inr p) f.val g.val x y) b =
        f.val (splice (.inr p) (ofFinite F G b) y) •
          functionInfiniteSlice F G g.val (finite F G (splice (.inr p) x (ofFinite F G b))) := by
      funext a
      simp only [functionInfiniteSlice, sliceProduct, (spliceFiniteInfinite p a b x y).1,
        (spliceFiniteInfinite p a b x y).2, Pi.smul_apply, smul_eq_mul]
    rw [he]
    exact Submodule.smul_mem _ _ (hinf _)
  · obtain ⟨L, hL⟩ := sliceLevel p (⟨U, hU⟩ : OpenSubgroup Af) ⟨V, hV⟩
    refine ⟨L.toSubgroup, L.isOpen, ?_⟩
    intro k hk t
    obtain ⟨r, hr, s, hs, er, es⟩ := hL k hk
    have h := split_right (.inr p) t (ofFinite F G k) x y
    unfold sliceProduct
    rw [h.1, h.2, er, es, hfu r hr, hgv s hs]

private theorem sliceBound (p : FinitePlace F) (hd : D.Separated (.inr p))
    (b c : D.Bound) : ∃ d : D.Bound, d.coeff = c.coeff ∧
    ∀ f g : A → ℂ, D.HasBound b f → D.HasBound c g →
      ∀ x y, D.HasBound d (sliceProduct (.inr p) f g x y) := by
  obtain ⟨L, hL⟩ := sliceLevel p b.level c.level
  let d : D.Bound := ⟨c.coeff, c.finite, L ⊓ D.Kf, inf_le_right⟩
  refine ⟨d, rfl, ?_⟩
  intro f g hf hg x y
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    have he : (fun k : D.K => sliceProduct (.inr p) f g x y ((ofInfinite F G k.val)⁻¹ * t)) =
        f (splice (.inr p) t y) •
          (fun k : D.K => g ((ofInfinite F G k.val)⁻¹ * splice (.inr p) x t)) := by
      funext k
      have h := split_left (.inr p) t (ofInfinite F G k.val⁻¹) x y
      unfold sliceProduct
      rw [← map_inv, h.1, h.2, (spliceInfinite p _).1, (spliceInfinite p _).2, one_mul]
      simp only [map_inv, Pi.smul_apply, smul_eq_mul]
    rw [he]
    exact Submodule.smul_mem _ _ (hg.1 _)
  · intro t
    have he : (fun k : D.K => sliceProduct (.inr p) f g x y (t * D.θ (ofInfinite F G k.val))) =
        f (splice (.inr p) t y) •
          (fun k : D.K => g (splice (.inr p) x t * D.θ (ofInfinite F G k.val))) := by
      funext k
      have h := split_right (.inr p) t (D.θ (ofInfinite F G k.val)) x y
      have h₁ := hd.twist (ofInfinite F G k.val) 1
      have h₂ := hd.twist 1 (ofInfinite F G k.val)
      rw [(spliceInfinite p _).1, map_one] at h₁
      rw [(spliceInfinite p _).2, map_one] at h₂
      unfold sliceProduct
      rw [h.1, h.2, ← h₁, ← h₂, mul_one]
      rfl
    rw [he]
    exact Submodule.smul_mem _ _ (hg.2.1 _)
  · intro k hk t
    obtain ⟨r, hr, s, hs, er, es⟩ := hL k hk.1
    have h := split_left (.inr p) t (ofFinite F G k) x y
    unfold sliceProduct
    rw [h.1, h.2, er, es, hf.2.2.1 r hr, hg.2.2.1 s hs]
  · intro k hk t
    obtain ⟨r, hr, s, hs, er, es⟩ := hL k hk.1
    have h := split_right (.inr p) t (D.θ (ofFinite F G k)) x y
    have h₁ := hd.twist (ofFinite F G k) 1
    have h₂ := hd.twist 1 (ofFinite F G k)
    rw [er, map_one] at h₁
    rw [es, map_one] at h₂
    unfold sliceProduct
    rw [h.1, h.2, ← h₁, ← h₂, hf.2.2.2 r hr, hg.2.2.2 s hs]

private theorem sliceSpace (p : FinitePlace F) (hd : D.Separated (.inr p))
    (f g : D.symmetric σ) (x y : A) :
    sliceProduct (.inr p) f.val g.val x y ∈ D.symmetric σ := by
  obtain ⟨b, hb⟩ := f.property.1.2.2.2
  obtain ⟨c, hc⟩ := g.property.1.2.2.2
  obtain ⟨d, _, h⟩ := sliceBound p hd b c
  exact ⟨⟨sliceSmooth p f g x y, sliceCompact hd f.property.1.2.1 g.property.1.2.1 x y,
    sliceCentral hd f g x y, d, h f.val g.val hb hc x y⟩, sliceSymmetry f g x y⟩

end HeckeData

theorem finiteSlices : FiniteSlicesStatement := by
  intro h F _ _ G _ D σ p hd
  constructor
  · apply (h D σ (.inr p)).1.mpr
    intro f g x y
    have hy : atPlace F G (.inr p) y.val = 1 := y.property _ (Finset.mem_singleton_self _)
    have he : multiplyAt (.inr p) (fun a => f.val (ofPlace F G (.inr p) a * y.val))
        (fun b => g.val (ofPlace F G (.inr p) x * b.val)) =
        sliceProduct (.inr p) f.val g.val (ofPlace F G (.inr p) x) y.val := by
      funext t
      simp only [multiplyAt, sliceProduct, splice, awayPart, hy, map_one, inv_one,
        one_mul, atPlace_ofPlace_same]
    rw [he]
    exact sliceSpace p hd f g _ _
  · intro b c
    obtain ⟨d, he, hf⟩ := sliceBound p hd b c
    exact ⟨d, he, fun f g hb hc x y =>
      ⟨sliceSpace p hd f g x y, hf f.val g.val hb hc x y⟩⟩

end Langlands.Stabilization.Global
