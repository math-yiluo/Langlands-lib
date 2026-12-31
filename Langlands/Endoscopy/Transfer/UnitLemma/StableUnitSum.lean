import Langlands.Endoscopy.SimultaneousTransfer.Centralizer

/-! # Stable sums over classes meeting the unit -/

noncomputable section
open MeasureTheory Topology

namespace Langlands.Endoscopy.Transfer.UnitLemma

open QuotientIntegration SimultaneousTransfer
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w s t

/-- Comparison on the contributing part of a geometric class. Here `B` is
the integral part of the group class, `S` the rational Lie class and `L`
the lattice. The map `c` includes the torsion factor. -/
structure StableUnitChart {G : Type u} [Group G] {D : Type v} [Group D]
    {A : Type w} [Group A] {V : Type s} [MulAction D V] (r : G →* A) (i : D →* G)
    (K : Subgroup G) (U : Subgroup A) (B : Set A) (S L : Set V) (c : V → A) : Prop where
  level : ∀ k ∈ K, r k ∈ U
  integral : ∀ X ∈ S, X ∈ L → c X ∈ B
  covers : ∀ b ∈ B, ∃ X ∈ S, X ∈ L ∧ ∃ k ∈ K, (r k)⁻¹ * c X * r k = b
  transporter : ∀ X ∈ S, ∀ Y ∈ S, ∀ x, (r x)⁻¹ * c X * r x = c Y ↔
    ∃ a, i a = x ∧ a⁻¹ • X = Y
  support : ∀ X ∈ S, ∀ x, (r x)⁻¹ * c X * r x ∈ U → ∃ a, ∃ k ∈ K, x = i a * k
  restrict : ∀ X ∈ S, ∀ a, (r (i a))⁻¹ * c X * r (i a) ∈ U ↔ a⁻¹ • X ∈ L

/-- Waldspurger §5.4 (2) through (4) and the comparison of the sums before
central projection, for arbitrary integral representatives. -/
def StableUnitSumStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {D : Type v} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D]
    [MeasurableSpace D] [BorelSpace D]
    {A : Type w} [Group A] {V : Type s} [MulAction D V] (r : G →* A) (i : D →* G),
    IsClosedEmbedding i → ∀ (K : OpenSubgroup G), IsCompact (K : Set G) →
    ∀ (U : Subgroup A) (B : Set A) (S L : Set V) (c : V → A),
    StableUnitChart r i K.toSubgroup U B S L c →
    ∀ {J : Type t} [Fintype J] (b : J → A), (∀ j, b j ∈ B) →
    (∀ y ∈ B, ∃! j, ∃ x : G, (r x)⁻¹ * b j * r x = y) →
    ∃ (X : J → V) (k : J → G),
      (∀ j, X j ∈ S ∧ X j ∈ L ∧ k j ∈ K ∧ (r (k j))⁻¹ * c (X j) * r (k j) = b j) ∧
      (∀ Y ∈ S, Y ∈ L → ∃! j, ∃ a : D, a⁻¹ • X j = Y) ∧
      (∀ j j' (x : G), (r x)⁻¹ * b j * r x = b j' ↔
        ∃ a, i a = k j * x * (k j')⁻¹ ∧ a⁻¹ • X j = X j') ∧
      ∀ (dg : Measure G) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
        (dd : Measure D) [dd.IsHaarMeasure] [dd.IsMulRightInvariant],
        dg.real K = 1 → dd.real {a | i a ∈ K} = 1 →
        ∀ (Z : J → Subgroup G) (T : J → Subgroup D)
          (m : ∀ j, OrbitMeasure dg (Z j)) (n : ∀ j, OrbitMeasure dd (T j))
          (e : ∀ j, T j ≃ₜ* Z j),
          (∀ j (a : T j), (e j a).val = (k j)⁻¹ * i a.val * k j) →
          (∀ j, MeasurePreserving (e j) (n j).dh (m j).dh) →
          ∀ (f : ∀ j, LeftQuotient (Z j) → ℂ) (l : ∀ j, LeftQuotient (T j) → ℂ),
          (∀ j x, f j (leftQuotientMap (Z j) x) =
            (U : Set A).indicator (fun _ => (1 : ℂ)) ((r x)⁻¹ * b j * r x)) →
          (∀ j a, l j (leftQuotientMap (T j) a) = L.indicator (fun _ => (1 : ℂ)) (a⁻¹ • X j)) →
          (∀ j, Integrable (f j) (m j).ν ↔ Integrable (l j) (n j).ν) ∧
          (∑ j, ∫ q, f j q ∂(m j).ν) = ∑ j, ∫ q, l j q ∂(n j).ν

end Langlands.Endoscopy.Transfer.UnitLemma
