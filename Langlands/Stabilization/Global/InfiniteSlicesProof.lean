import Langlands.Stabilization.Global.InfiniteSlices
import Langlands.Global.AdelicL2CommonLevel
import Mathlib.RingTheory.Finiteness.Subalgebra

/-! # Products of slices at an infinite place -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Manifold ContDiff
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.Stabilization.Global
open HeckeData

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]

namespace HeckeData.ArchSlice

local notation "A" => AdelicGroupPoints F G
local notation "Af" => FiniteAdelicGroupPoints F G
local notation "Ai" => InfiniteAdelicGroupPoints F G

variable {D : HeckeData F G} {σ : Symmetries F G} {v : Place F}

private theorem at_splice (v : Place F) (x y : A) :
    atPlace F G v (splice v x y) = atPlace F G v x := by
  simp only [splice, awayPart, map_mul, map_inv, atPlace_ofPlace_same, inv_mul_cancel, mul_one]

private theorem away_splice {w : Place F} (hw : w ≠ v) (x y : A) :
    atPlace F G w (splice v x y) = atPlace F G w y := by
  simp only [splice, awayPart, map_mul, map_inv, atPlace_ofPlace_of_ne F G v w hw,
    inv_one, one_mul]

private theorem continuous_splice (v : Place F) : Continuous (fun z : A × A => splice v z.1 z.2) := by
  have h := (continuous_ofPlace F G v).comp (atPlace F G v).continuous
  exact (h.comp continuous_fst).mul ((h.comp continuous_snd).inv.mul continuous_snd)

private theorem splice_mul (v : Place F) (x y a b : A) :
    splice v (x * a) (y * b) = splice v x y * splice v a b := by
  apply ext_atPlace F G
  intro w
  by_cases h : w = v
  · subst w; simp only [map_mul, at_splice]
  · simp only [map_mul, away_splice h]

private theorem splice_same (v : Place F) (x : A) : splice v x x = x := by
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

private theorem spliceCont {Z : Type} [TopologicalSpace Z] (v : Place F)
    (f g : Z → A) (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun z => splice v (f z) (g z)) := by
  have h := (continuous_splice (G := G) v).comp (hf.prodMk hg)
  exact h

variable (w : InfinitePlace F)

private theorem finite_splice (x y : A) :
    finite F G (splice (.inl w) x y) = finite F G y := by
  have h : ofFinite F G (finite F G (splice (.inl w) x y)) = ofFinite F G (finite F G y) := by
    apply ext_atPlace F G
    rintro (u | p)
    · rw [atPlace_inl_ofFinite, atPlace_inl_ofFinite]
    · change atFinitePlace F G p _ = atFinitePlace F G p _
      rw [atFinitePlace_eq_finite, atFinitePlace_eq_finite, finite_ofFinite, finite_ofFinite,
        ← atFinitePlace_eq_finite, ← atFinitePlace_eq_finite]
      exact away_splice (by simp : (Sum.inr p : Place F) ≠ .inl w) _ _
  simpa only [finite_ofFinite] using congrArg (finite F G) h

private theorem splice_pair (x y : A) :
    pair F G (infinite F G (splice (.inl w) x y)) (finite F G y) = splice (.inl w) x y := by
  rw [← finite_splice w x y, pair_projections]

private theorem splice_finite (k : Af) :
    splice (.inl w) (ofFinite F G k) 1 = 1 ∧
    splice (.inl w) 1 (ofFinite F G k) = ofFinite F G k := by
  simp only [splice, awayPart, atPlace_inl_ofFinite, map_one, inv_one, one_mul, and_self]

private theorem compactAt (hm : Langlands.CompactIwasawa.IsMaximalCompact D.K) :
    D.CompactAt w := by
  let m : Ai × Ai →* Ai := {
    toFun := fun p => infinite F G (splice (.inl w) (ofInfinite F G p.1) (ofInfinite F G p.2))
    map_one' := by simp only [Prod.fst_one, Prod.snd_one, splice_same, map_one]
    map_mul' := by
      intro a b
      simp only [Prod.fst_mul, Prod.snd_mul, map_mul, splice_mul] }
  have hc : Continuous m := (infinite F G).continuous.comp (spliceCont (.inl w) _ _
    ((ofInfinite F G).continuous.comp continuous_fst)
    ((ofInfinite F G).continuous.comp continuous_snd))
  have hM : (D.K.prod D.K).map m = D.K := by
    apply hm.2
    · rw [Subgroup.coe_map, Subgroup.coe_prod]
      exact (hm.1.prod hm.1).image hc
    · intro k hk
      refine ⟨(k,k), ⟨hk,hk⟩, ?_⟩
      change infinite F G (splice (.inl w) (ofInfinite F G k) (ofInfinite F G k)) = k
      rw [splice_same, infinite_ofInfinite]
  intro k l
  exact hM.le (show m (k.val,l.val) ∈ (D.K.prod D.K).map m from
    ⟨(k.val,l.val), ⟨k.property,l.property⟩, rfl⟩)

private theorem splitCompact (hk : D.CompactAt w) :
    ∃ r s : D.K → D.K, ∀ k : D.K,
      splice (.inl w) (ofInfinite F G k.val) 1 = ofInfinite F G (r k).val ∧
      splice (.inl w) 1 (ofInfinite F G k.val) = ofInfinite F G (s k).val := by
  let proj (a b : D.K) : D.K := ⟨_, hk a b⟩
  have h (a b : D.K) : splice (.inl w) (ofInfinite F G a.val) (ofInfinite F G b.val) =
      ofInfinite F G (proj a b).val := by
    conv_rhs => rw [ofInfinite_eq_pair]
    simpa only [finite_ofInfinite] using
      (splice_pair w (ofInfinite F G a.val) (ofInfinite F G b.val)).symm
  exact ⟨fun k => proj k 1, fun k => proj 1 k, fun k => by
    simpa only [Subgroup.coe_one, map_one] using And.intro (h k 1) (h 1 k)⟩

section Smooth

open scoped Classical

private def placeFactor (u₀ : Langlands.Global.InfinitePlace F) : NumberField.InfiniteAdeleRing F := fun u => if u = u₀ then 1 else 0

private theorem evaluation_splice (x y : A) (a : Γ(G.X.left, ⊤)) :
    G.affinePointEvaluation (CommAlgCat.of F (NumberField.InfiniteAdeleRing F))
      (infinite F G (splice (.inl w) x y)) a =
    placeFactor w * G.affinePointEvaluation (CommAlgCat.of F (NumberField.InfiniteAdeleRing F))
      (infinite F G x) a +
    (1 - placeFactor w) * G.affinePointEvaluation (CommAlgCat.of F (NumberField.InfiniteAdeleRing F))
      (infinite F G y) a := by
  funext u
  let e (z : A) := G.affinePointEvaluation (CommAlgCat.of F (NumberField.InfiniteAdeleRing F))
    (infinite F G z) a
  have h (z : A) : e z u = G.affinePointEvaluation (CommAlgCat.of F u.Completion)
      (atPlace F G (.inl u) z) a := by
    unfold e
    rw [← InfiniteAdelicGroupPoints.atPlace_evaluation, ← atInfinitePlace_eq_atPlace_infinite]
    rfl
  change e (splice (.inl w) x y) u = placeFactor w u * e x u + (1 - placeFactor w u) * e y u
  rw [h, h, h]
  by_cases hu : u = w
  · subst u
    simp only [placeFactor, ite_true, one_mul, sub_self, zero_mul, add_zero, at_splice]
  · simp only [placeFactor, hu, ite_false, zero_mul, sub_zero, one_mul, zero_add,
      away_splice (by simpa using hu : (Sum.inl u : Place F) ≠ .inl w)]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type} [TopologicalSpace M] [ChartedSpace E M]

private abbrev Plot (p : M → Ai) :=
  G.CoordinateSmooth (CommAlgCat.of F (NumberField.InfiniteAdeleRing F))
    (B := NumberField.mixedEmbedding.mixedSpace F) (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom
    𝓘(ℝ, E) p

private theorem splicePlot (p q : M → A)
    (hp : Plot (E := E) (fun z => infinite F G (p z))) (hq : Plot (E := E) (fun z => infinite F G (q z))) :
    Plot (E := E) (fun z => infinite F G (splice (.inl w) (p z) (q z))) := by
  intro a
  let c := (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom
  let mul := ContinuousLinearMap.mul ℝ (NumberField.mixedEmbedding.mixedSpace F)
  have h₁ := ((mul (c (placeFactor w))).contDiff.contMDiff).comp (hp a)
  have h₂ := ((mul (c (1 - placeFactor w))).contDiff.contMDiff).comp (hq a)
  convert h₁.add h₂ using 1
  funext z
  dsimp only
  rw [evaluation_splice w (p z) (q z) a, map_add, map_mul, map_mul]
  rfl

private theorem smoothComposition (f : D.symmetric σ) (p q : M → A)
    (hp : Plot (E := E) (fun z => infinite F G (p z))) (hq : Plot (E := E) (fun z => infinite F G (q z)))
    (b : Af) (hb : ∀ z, finite F G (q z) = b) :
    ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun z => f.val (splice (.inl w) (p z) (q z))) := by
  have h := f.property.1.1.2.1 b E M _ (splicePlot w p q hp hq)
  have e (z : M) : pair F G (infinite F G (splice (.inl w) (p z) (q z))) b =
      splice (.inl w) (p z) (q z) := by rw [← hb z, splice_pair]
  simpa only [functionInfiniteSlice, e] using h

private theorem sliceSmooth (f g : D.symmetric σ) (x y : A) :
    IsAdelicSmoothFunction F G (sliceProduct (.inl w) f.val g.val x y) := by
  obtain ⟨L,hL,hg⟩ := g.property.1.1.2.2
  refine ⟨?_, ?_, L, hL, ?_⟩
  · exact (f.property.1.1.1.comp (spliceCont (.inl w) _ _ continuous_id continuous_const)).mul
      (g.property.1.1.1.comp (spliceCont (.inl w) _ _ continuous_const continuous_id))
  · intro b E _ _ M _ _ p hp
    have h : Plot (E := E) (fun z => infinite F G (pair F G (p z) b)) := by
      simp only [infinite_pair]
      exact hp
    have hf := smoothComposition w f (fun z => pair F G (p z) b) (fun _ => y) h
      (fun _ => contMDiff_const) (finite F G y) (fun _ => rfl)
    have hg' := smoothComposition w g (fun _ => x) (fun z => pair F G (p z) b)
      (fun _ => contMDiff_const) h b (fun z => finite_pair F G (p z) b)
    exact (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp (hf.prodMk_space hg')
  · intro k hk t
    have h := split_right (.inl w) t (ofFinite F G k) x y
    unfold sliceProduct
    rw [h.1, h.2, (splice_finite w k).1, (splice_finite w k).2, mul_one, hg k hk]

end Smooth

private theorem splice_inv (a b : A) :
    splice (.inl w) a⁻¹ b⁻¹ = (splice (.inl w) a b)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← splice_mul, inv_mul_cancel, inv_mul_cancel, splice_same]

private theorem sliceBound (hd : D.Separated (.inl w)) (hK : D.CompactAt w)
    (b c : D.Bound) : ∃ d : D.Bound, d.level = c.level ∧
    ∀ f g : A → ℂ, D.HasBound b f → D.HasBound c g →
      ∀ x y, D.HasBound d (sliceProduct (.inl w) f g x y) := by
  obtain ⟨r,s,hs⟩ := splitCompact w hK
  let R := LinearMap.funLeft ℂ ℂ r
  let S := LinearMap.funLeft ℂ ℂ s
  let P := b.coeff.map R * c.coeff.map S
  have hP : FiniteDimensional ℂ P := Module.Finite.iff_fg.mpr
    (((Module.Finite.iff_fg.mp b.finite).map R).mul ((Module.Finite.iff_fg.mp c.finite).map S))
  have mem (u v : D.K → ℂ) (hu : u ∈ b.coeff) (hv : v ∈ c.coeff) :
      (fun k => u (r k) * v (s k)) ∈ P := by
    exact Submodule.mul_mem_mul (show R u ∈ b.coeff.map R from ⟨u, hu, rfl⟩)
      (show S v ∈ c.coeff.map S from ⟨v, hv, rfl⟩)
  refine ⟨⟨P, hP, c.level, c.le⟩, rfl, ?_⟩
  intro f g hf hg x y
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    have h := mem _ _ (hf.1 (splice (.inl w) t y)) (hg.1 (splice (.inl w) x t))
    convert h using 1
    funext k
    have e := split_left (.inl w) t (ofInfinite F G k.val)⁻¹ x y
    have e₁ := splice_inv w (ofInfinite F G k.val) 1
    have e₂ := splice_inv w 1 (ofInfinite F G k.val)
    rw [inv_one, (hs k).1] at e₁
    rw [inv_one, (hs k).2] at e₂
    unfold sliceProduct
    rw [e.1, e.2, e₁, e₂]
  · intro t
    have h := mem _ _ (hf.2.1 (splice (.inl w) t y)) (hg.2.1 (splice (.inl w) x t))
    convert h using 1
    funext k
    have e := split_right (.inl w) t (D.θ (ofInfinite F G k.val)) x y
    have e₁ := hd.twist (ofInfinite F G k.val) 1
    have e₂ := hd.twist 1 (ofInfinite F G k.val)
    rw [(hs k).1, map_one] at e₁
    rw [(hs k).2, map_one] at e₂
    unfold sliceProduct
    rw [e.1, e.2, ← e₁, ← e₂]
  · intro k hk t
    have e := split_left (.inl w) t (ofFinite F G k) x y
    unfold sliceProduct
    rw [e.1, e.2, (splice_finite w k).1, (splice_finite w k).2, one_mul, hg.2.2.1 k hk]
  · intro k hk t
    have e := split_right (.inl w) t (D.θ (ofFinite F G k)) x y
    have e₁ := hd.twist (ofFinite F G k) 1
    have e₂ := hd.twist 1 (ofFinite F G k)
    rw [(splice_finite w k).1, map_one] at e₁
    rw [(splice_finite w k).2, map_one] at e₂
    unfold sliceProduct
    rw [e.1, e.2, ← e₁, ← e₂, mul_one, hg.2.2.2 k hk]

private theorem sliceSpace (hd : D.Separated (.inl w)) (hK : D.CompactAt w)
    (f g : D.symmetric σ) (x y : A) :
    sliceProduct (.inl w) f.val g.val x y ∈ D.symmetric σ := by
  obtain ⟨b, hb⟩ := f.property.1.2.2.2
  obtain ⟨c, hc⟩ := g.property.1.2.2.2
  obtain ⟨d, _, h⟩ := sliceBound w hd hK b c
  exact ⟨⟨sliceSmooth w f g x y, sliceCompact hd f.property.1.2.1 g.property.1.2.1 x y,
    sliceCentral hd f g x y, d, h f.val g.val hb hc x y⟩, sliceSymmetry f g x y⟩

end HeckeData.ArchSlice

open HeckeData.ArchSlice

theorem infiniteSlices : InfiniteSlicesStatement := by
  intro h F _ _ G _ D σ w
  refine ⟨compactAt w, ?_⟩
  intro hd hK
  constructor
  · apply (h D σ (.inl w)).1.mpr
    intro f g x y
    have hy : atPlace F G (.inl w) y.val = 1 := y.property _ (Finset.mem_singleton_self _)
    have he : multiplyAt (.inl w) (fun a => f.val (ofPlace F G (.inl w) a * y.val))
        (fun b => g.val (ofPlace F G (.inl w) x * b.val)) =
        sliceProduct (.inl w) f.val g.val (ofPlace F G (.inl w) x) y.val := by
      funext t
      simp only [multiplyAt, sliceProduct, splice, awayPart, hy, map_one, inv_one,
        one_mul, atPlace_ofPlace_same]
    rw [he]
    exact sliceSpace w hd hK f g _ _
  · intro b c
    obtain ⟨d, he, hf⟩ := sliceBound w hd hK b c
    exact ⟨d, he, fun f g hb hc x y =>
      ⟨sliceSpace w hd hK f g x y, hf f.val g.val hb hc x y⟩⟩

end Langlands.Stabilization.Global
