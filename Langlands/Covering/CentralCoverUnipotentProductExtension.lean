import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Tactic.Group
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Compactness.SigmaCompact

/-! # Measurable extension from lifted subgroup products

For two σ-compact subgroups, compatibility of the lifts on the conjugated
intersection makes continuous evaluation of the lifted products constant on
the fibers of multiplication. Closed preimages have σ-compact images under
multiplication, so the resulting function extends measurably by zero. -/

noncomputable section

universe u v

open Function Set

set_option autoImplicit false

namespace Langlands.Covering.CentralCover

private theorem measurableSet_of_isSigmaCompact {Y : Type v} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] {s : Set Y} (hs : IsSigmaCompact s) : MeasurableSet s := by
  obtain ⟨K, hK, rfl⟩ := hs
  exact MeasurableSet.iUnion fun n => (hK n).isClosed.measurableSet

private theorem exists_measurable_extension_of_continuous_fibers
    {X Y : Type u} [TopologicalSpace X] [SigmaCompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
    (p : X → Y) (hp : Continuous p) (f : X → ℂ) (hf : Continuous f)
    (hfiber : ∀ x y, p x = p y → f x = f y) :
    ∃ ψ : Y → ℂ, Measurable ψ ∧ (∀ x, ψ (p x) = f x) ∧ (∀ y ∉ range p, ψ y = 0) := by
  classical
  let ψ (y : Y) : ℂ := if h : y ∈ range p then f h.choose else 0
  have hvalue (x : X) : ψ (p x) = f x := by
    have hx : p x ∈ range p := mem_range_self x
    simp only [ψ, dite_eq_left hx]
    exact hfiber _ _ hx.choose_spec
  have houtside (y : Y) (hy : y ∉ range p) : ψ y = 0 := by
    simp only [ψ, dite_eq_right hy]
  refine ⟨ψ, measurable_of_isClosed fun s hs => ?_, hvalue, houtside⟩
  have hpre : ψ ⁻¹' s = p '' (f ⁻¹' s) ∪ {y | y ∉ range p ∧ (0 : ℂ) ∈ s} := by
    ext y
    by_cases hy : y ∈ range p
    · obtain ⟨x, rfl⟩ := hy
      rw [mem_preimage, hvalue]
      constructor
      · exact fun h => Or.inl ⟨x, h, rfl⟩
      · rintro (⟨z, hz, hzx⟩ | ⟨hne, -⟩)
        · change f z ∈ s at hz
          rwa [hfiber z x hzx] at hz
        · exact (hne (mem_range_self x)).elim
    · have hnot : y ∉ p '' (f ⁻¹' s) :=
        fun ⟨x, _, hxy⟩ => hy ⟨x, hxy⟩
      simp only [mem_preimage, houtside y hy, mem_union, hnot, false_or, mem_ofPred_eq,
        hy, not_false_eq_true, true_and]
  have hrange : MeasurableSet (range p) := by
    rw [← image_univ]
    exact measurableSet_of_isSigmaCompact (isSigmaCompact_univ.image hp)
  have himage : MeasurableSet (p '' (f ⁻¹' s)) :=
    measurableSet_of_isSigmaCompact
      ((isSigmaCompact_univ.of_isClosed_subset (hs.preimage hf) (subset_univ _)).image hp)
  rw [hpre]
  refine himage.union ?_
  by_cases h : (0 : ℂ) ∈ s
  · simp only [h, and_true]
    exact hrange.compl
  · simp [h]

/-- Measurable extension of evaluation on lifted products of two subgroups,
with a fixed element between the factors. Compatibility is imposed on the
conjugated intersection. -/
def UnipotentProductExtensionStatement : Prop :=
  ∀ (H : Type u) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [MeasurableSpace H] [BorelSpace H]
    (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (L N : Subgroup H) [SigmaCompactSpace L] [SigmaCompactSpace N]
    (t : H) (liftT : E) (jL : L →* E) (jN : N →* E),
    Continuous jL → Continuous jN →
    (∀ (a : L) (n : N), a.val * t = t * n.val → jL a * liftT = liftT * jN n) →
    ∀ (Φ : E → ℂ), Continuous Φ → ∀ e : E,
      ∃ ψ : H → ℂ, Measurable ψ ∧
        (∀ (a : L) (n : N), ψ (a.val * t * n.val) = Φ (jL a * liftT * jN n * e)) ∧
        ∀ a : L, (∀ x : E, Φ (jL a * x) = Φ x) → ∀ x : H, ψ (a.val * x) = ψ x

theorem unipotentProductExtension : UnipotentProductExtensionStatement.{u, v} := by
  intro H _ _ _ _ _ _ E _ _ _ L N _ _ t liftT jL jN hjL hjN hcompat Φ hΦ e
  let prod (a : L × N) := a.1.val * t * a.2.val
  let f (a : L × N) := Φ (jL a.1 * liftT * jN a.2 * e)
  have hp : Continuous prod :=
    ((continuous_subtype_val.comp continuous_fst).mul continuous_const).mul
      (continuous_subtype_val.comp continuous_snd)
  have hf : Continuous f :=
    hΦ.comp ((((hjL.comp continuous_fst).mul continuous_const).mul
      (hjN.comp continuous_snd)).mul continuous_const)
  have hagree (a b : L × N) (hab : prod a = prod b) : f a = f b := by
    let delta := b.1⁻¹ * a.1
    let eta := b.2 * a.2⁻¹
    have hdelta : delta.val * t = t * eta.val := by
      change b.1.val⁻¹ * a.1.val * t = t * (b.2.val * a.2.val⁻¹)
      calc
        _ = b.1.val⁻¹ * prod a * a.2.val⁻¹ := by dsimp only [prod]; group
        _ = b.1.val⁻¹ * prod b * a.2.val⁻¹ := by rw [hab]
        _ = _ := by dsimp only [prod]; group
    have hmove := hcompat delta eta hdelta
    have hL : a.1 = b.1 * delta := by simp [delta]
    have hN : eta * a.2 = b.2 := by simp [eta]
    change Φ (jL a.1 * liftT * jN a.2 * e) = Φ (jL b.1 * liftT * jN b.2 * e)
    rw [hL, map_mul, mul_assoc (jL b.1), hmove, mul_assoc (jL b.1), mul_assoc liftT,
      ← map_mul, hN, ← mul_assoc (jL b.1)]
  obtain ⟨ψ, hm, hvalue, houtside⟩ :=
    exists_measurable_extension_of_continuous_fibers prod hp f hf hagree
  refine ⟨ψ, hm, fun a n => hvalue (a, n), fun a hinv x => ?_⟩
  by_cases hx : x ∈ range prod
  · obtain ⟨⟨b, n⟩, rfl⟩ := hx
    have hmul : a.val * prod (b, n) = prod (a * b, n) := by
      simp only [prod, Subgroup.coe_mul, mul_assoc]
    rw [hmul, hvalue, hvalue]
    simpa only [f, map_mul, mul_assoc] using hinv (jL b * liftT * jN n * e)
  · have hax : a.val * x ∉ range prod := by
      rintro ⟨⟨b, n⟩, hb⟩
      apply hx
      refine ⟨(a⁻¹ * b, n), ?_⟩
      have h := congrArg (fun y : H => a.val⁻¹ * y) hb
      simpa only [prod, Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc, inv_mul_cancel_left]
        using h
    rw [houtside _ hax, houtside _ hx]

end Langlands.Covering.CentralCover
