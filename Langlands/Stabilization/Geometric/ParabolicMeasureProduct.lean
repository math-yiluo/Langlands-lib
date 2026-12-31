import Langlands.Stabilization.Geometric.ParabolicConjugacyMeasure

/-! # Parabolic pushforwards on rectangles and their local scalars -/

noncomputable section
open MeasureTheory
open scoped Classical NNReal ENNReal
set_option autoImplicit false

universe u
namespace Langlands.Stabilization.Geometric

/-- In product coordinates for the Levi, radical and compact variables,
the parabolic measure factors on rectangles. Comparison with a product
orbital image recovers a unique positive scalar at each place. -/
def ParabolicMeasureProductStatement : Prop :=
  ∀ {I : Type u} [Fintype I] {G L : Type u} [Group G] [MeasurableSpace G]
    [MeasurableMul₂ G] [MeasurableInv G] [MeasurableSpace L] {M U K : Subgroup G}
    {X Y Z H : I → Type u} [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSpace (Y i)]
    [∀ i, MeasurableSpace (Z i)] [∀ i, MeasurableSpace (H i)]
    (m : Measure L) (l : ∀ i, Measure (X i)) (du : ∀ i, Measure (Y i))
    (dk : ∀ i, Measure (Z i)) [∀ i, SigmaFinite (l i)] [∀ i, SigmaFinite (du i)]
    [∀ i, SigmaFinite (dk i)] (p : L → ∀ i, X i) (j : L → M)
    (a : (∀ i, Y i) → U) (b : (∀ i, Z i) → K) (e : G → ∀ i, H i)
    (f : ∀ i, (X i × Y i) × Z i → H i),
    MeasurePreserving p m (Measure.pi l) → Measurable j → Measurable a → Measurable b →
    MeasurableEmbedding e → (∀ i, Measurable (f i)) →
    (∀ x y z i, e (parabolicOrbitMap ((j x,a y),b z)) i = f i ((p x i,y i),z i)) →
    let ρ := parabolicMeasure (m.map j) ((Measure.pi du).map a) ((Measure.pi dk).map b)
    let ω := fun i => (((l i).prod (du i)).prod (dk i)).map (f i)
    (∀ s : ∀ i, Set (H i), (∀ i, MeasurableSet (s i)) →
      ρ (e ⁻¹' Set.pi Set.univ s) = ∏ i, ω i (s i)) ∧
    ∀ (n : Measure G) (ν : ∀ i, Measure (H i)) [∀ i, SigmaFinite (ν i)],
      n.map e = Measure.pi ν → (∀ i, ∃ s, MeasurableSet s ∧ 0 < ν i s ∧ ν i s < ∞) →
      ∀ t : ℝ≥0, t ≠ 0 → (ρ = (t : ℝ≥0∞) • n ↔
        ∃! c : I → ℝ≥0, (∏ i, c i) = t ∧ ∀ i, c i ≠ 0 ∧ ω i = (c i : ℝ≥0∞) • ν i)

end Langlands.Stabilization.Geometric
