import Langlands.Endoscopy.GlobalPacket.Exhaustion.BoundedSlices

/-! # Iterated approximation with controlled type and fixed finite factor -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
open Langlands.Stabilization.Global.HeckeData

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
namespace BoundedSlices
variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {D : HeckeData F G} {σ : Symmetries F G}
local notation "A" => AdelicGroupPoints F G
local notation "I" => NumberField.InfinitePlace F

private theorem splice_here (v : Place F) (x y : A) :
    atPlace F G v (splice v x y) = atPlace F G v x := by
  rw [splice, map_mul, atPlace_ofPlace_same, (awayPart v y).property v
    (Finset.mem_singleton_self v), mul_one]

private theorem splice_other (v w : Place F) (hw : w ≠ v) (x y : A) :
    atPlace F G w (splice v x y) = atPlace F G w y := by
  simp only [splice, awayPart, map_mul, map_inv, atPlace_ofPlace_of_ne F G v w hw,
    inv_one, one_mul]

/-- The unseparated factor depends only on the coordinates in `S`. -/
private def Remaining (S : Finset I) (z : A → ℂ) (f : D.symmetric σ) : Prop :=
  ∃ (u : ∀ v : I, D.localTests σ (.inl v)) (a : A → ℂ),
    (∀ x y, (∀ v ∈ S, atPlace F G (.inl v) x = atPlace F G (.inl v) y) → a x = a y) ∧
    ∀ p, f.val p = (∏ v ∈ Sᶜ, (u v).val (atPlace F G (.inl v) p)) * a p * z p

private theorem separate {S : Finset I} {v : I} (hv : v ∉ S) {z : A → ℂ}
    (hz : ∀ i x y, z (splice (.inl i) x y) = z y)
    {f : D.symmetric σ} (hf : Remaining (insert v S) z f) (x y : A)
    (hs : sliceProduct (.inl v) f.val f.val x y ∈ D.symmetric σ) :
    Remaining S z (⟨_, hs⟩ : D.symmetric σ) := by
  obtain ⟨u, a, ha, he⟩ := hf
  let l : D.localTests σ (.inl v) :=
    ⟨fun t => f.val (ofPlace F G (.inl v) t * (awayPart (.inl v) y).val),
      Submodule.subset_span ⟨f, awayPart (.inl v) y, rfl⟩⟩
  refine ⟨Function.update u v l, fun p => a (splice (.inl v) x p), ?_, ?_⟩
  · intro p q hpq
    apply ha
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | h
    · rw [splice_here, splice_here]
    · have hn : Sum.inl i ≠ (Sum.inl v : Place F) := by
        intro h'
        exact hv ((Sum.inl.inj h') ▸ h)
      rw [splice_other _ _ hn, splice_other _ _ hn, hpq i h]
  · intro p
    have hc : Sᶜ = insert v (insert v S)ᶜ := by
      ext i
      by_cases hi : i = v <;> simp [hi, hv]
    have hprod : (∏ i ∈ (insert v S)ᶜ,
        (Function.update u v l i).val (atPlace F G (.inl i) p)) =
        ∏ i ∈ (insert v S)ᶜ, (u i).val (atPlace F G (.inl i) (splice (.inl v) x p)) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hn : i ≠ v := fun h => Finset.mem_compl.mp hi (by simp [h])
      rw [Function.update_of_ne hn, splice_other _ _ (fun h => hn (Sum.inl.inj h))]
    change f.val (splice (.inl v) p y) * f.val (splice (.inl v) x p) = _
    rw [hc, Finset.prod_insert (by simp), Function.update_self, hprod,
      he (splice (.inl v) x p), hz]
    simp only [mul_assoc]
    rfl

variable [LocallyOfFiniteType G.X.hom]

private theorem compact (hx : D.X = ⊥) (f : D.symmetric σ) : HasCompactSupport f.val := by
  obtain ⟨C, hC, h⟩ := f.property.1.2.1
  apply HasCompactSupport.of_support_subset_isCompact hC
  intro p hp
  obtain ⟨q, hq, z, hz⟩ := h _ hp
  have he : z.val = 1 := Subgroup.mem_bot.mp (hx.le z.property)
  rw [he, mul_one] at hz
  exact hz ▸ hq

private theorem toL1 (hx : D.X = ⊥) (σ : Symmetries F G) :
    ∃ L : D.symmetric σ →ₗ[ℂ] Lp ℂ 1 (Measure.haar : Measure A),
      ∀ f g, dist (L f) (L g) = (∫ p, ‖f.val p - g.val p‖ ∂Measure.haar) := by
  have hi (f : D.symmetric σ) : MemLp f.val 1 Measure.haar :=
    memLp_one_iff_integrable.mpr (f.property.1.1.1.integrable_of_hasCompactSupport (compact hx f))
  let L : D.symmetric σ →ₗ[ℂ] Lp ℂ 1 (Measure.haar : Measure A) :=
    { toFun f := (hi f).toLp f.val
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  refine ⟨L, fun f g => ?_⟩
  have h := (hi f).sub (hi g)
  rw [dist_eq_norm, ← map_sub]
  change ‖h.toLp (f.val - g.val)‖ = ∫ p, ‖(f.val - g.val) p‖ ∂Measure.haar
  rw [Lp.norm_toLp, eLpNorm_one_eq_lintegral_enorm h.aestronglyMeasurable,
    integral_norm_eq_lintegral_enorm h.aestronglyMeasurable]

private theorem spanLift (W : Set (A → ℂ)) {g : A → ℂ} (hg : g ∈ Submodule.span ℂ W)
    (L : D.symmetric σ →ₗ[ℂ] Lp ℂ 1 (Measure.haar : Measure A))
    (N : Submodule ℂ (Lp ℂ 1 (Measure.haar : Measure A)))
    (h : ∀ w ∈ W, ∃ hw : w ∈ D.symmetric σ, L ⟨w, hw⟩ ∈ N) :
    ∃ h' : g ∈ D.symmetric σ, L ⟨g, h'⟩ ∈ N := by
  induction hg using Submodule.span_induction with
  | mem w hw => exact h w hw
  | zero =>
    refine ⟨Submodule.zero_mem _, ?_⟩
    change L 0 ∈ N
    rw [map_zero]
    exact N.zero_mem
  | add a b _ _ ha hb =>
    obtain ⟨ha, hla⟩ := ha
    obtain ⟨hb, hlb⟩ := hb
    refine ⟨Submodule.add_mem _ ha hb, ?_⟩
    change L (⟨a,ha⟩ + ⟨b,hb⟩) ∈ N
    rw [map_add]
    exact N.add_mem hla hlb
  | smul c a _ ha =>
    obtain ⟨ha, hla⟩ := ha
    refine ⟨Submodule.smul_mem _ c ha, ?_⟩
    change L (c • ⟨a,ha⟩) ∈ N
    rw [map_smul]
    exact N.smul_mem c hla

private theorem iterate (h0 : CompactSlicesStatement) (h1 : SliceL1Statement)
    (h2 : AdelicSlicesStatement) (hp : PlaceTestsStatement) (hs : InfiniteSlicesStatement)
    (hx : D.X = ⊥) (hsep : ∀ v, D.Separated (.inl v)) (hk : ∀ v, D.CompactAt v)
    (L : D.symmetric σ →ₗ[ℂ] Lp ℂ 1 (Measure.haar : Measure A))
    (hL : ∀ f g, dist (L f) (L g) = (∫ p, ‖f.val p - g.val p‖ ∂Measure.haar)) (S : Finset I) :
    ∀ b : D.Bound, ∃ d : D.Bound, d.level = b.level ∧
    ∀ z : A → ℂ, (∀ v x y, z (splice (.inl v) x y) = z y) →
    ∀ f : D.symmetric σ, D.HasBound b f.val → Remaining S z f →
      L f ∈ ((Submodule.span ℂ (separatedAt D σ d z)).map L).topologicalClosure := by
  induction S using Finset.induction_on with
  | empty =>
    intro b
    refine ⟨b, rfl, ?_⟩
    rintro z _ f hb ⟨u, a, ha, he⟩
    apply Submodule.le_topologicalClosure
    refine ⟨f, Submodule.subset_span ⟨hb, a 1, u, ?_⟩, rfl⟩
    intro p
    simpa only [Finset.compl_empty, ha p 1 (by simp)] using he p
  | @insert v S hv ih =>
    intro b
    obtain ⟨b', he, hslice⟩ := ((hs hp D σ v).2 (hsep v) (hk v)).2 b b
    obtain ⟨d, hd, ih'⟩ := ih b'
    refine ⟨d, hd.trans he, ?_⟩
    intro z hz f hb hr
    let N := (Submodule.span ℂ (separatedAt D σ d z)).map L
    change L f ∈ (N.topologicalClosure : Set _)
    rw [← N.isClosed_topologicalClosure.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨g, hg, hg'⟩ := h2 h0 h1 (.inl v) f.val f.property.1.1.1 (compact hx f) ε hε
    obtain ⟨hm, hm'⟩ := spanLift _ hg L N.topologicalClosure (by
      rintro _ ⟨x, y, rfl⟩
      obtain ⟨hmem, hbound⟩ := hslice f f hb hb x y
      exact ⟨hmem, ih' z hz ⟨_, hmem⟩ hbound (separate hv hz hr x y hmem)⟩)
    refine ⟨L ⟨g,hm⟩, hm', ?_⟩
    rw [hL]
    exact hg'

end BoundedSlices

open BoundedSlices in
theorem boundedSlices : BoundedSlicesStatement := by
  intro h0 h1 h2 hp hs F _ _ G _ _ D σ hx hsep hk b
  obtain ⟨L, hL⟩ := toL1 hx σ
  obtain ⟨d, hd, h⟩ := iterate h0 h1 h2 hp hs hx hsep hk L hL Finset.univ b
  refine ⟨d, hd, ?_⟩
  rintro z hz f hb ⟨a, ha, he⟩ ε hε
  have hm := h z hz f hb ⟨0, a, fun x y e => ha x y (fun v => e v (Finset.mem_univ _)),
    fun p => by simp [he p]⟩
  obtain ⟨_, ⟨g, hg, rfl⟩, herr⟩ := Metric.mem_closure_iff.mp hm ε hε
  rw [hL] at herr
  exact ⟨g, hg, herr⟩

end Langlands.Endoscopy.GlobalPacket.Exhaustion
