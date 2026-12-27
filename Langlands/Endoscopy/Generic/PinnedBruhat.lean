import Langlands.Endoscopy.Generic.Datum
import Langlands.Endoscopy.Generic.WhittakerBruhat
import Mathlib.GroupTheory.Abelianization.Defs

/-! # Simple root sections for a Whittaker datum -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Group.RelativeWeylIndexing MeasureTheory
universe f g b w e

/-- Rational simple root sections, their torus weights, and compatible
representatives in the normalizer. The section of a multipliable root
only has to be additive after abelianization. -/
structure PinnedBruhat {F : Type f} [Field F] [TopologicalSpace F]
    {G : Type g} [Group G] [TopologicalSpace G] (D : WhittakerDatum F G)
    {B : Type b} [Fintype B] {W : Type w} [Group W] [Fintype W]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    (E : B → Type e) [∀ i, Field (E i)] where
  T : Subgroup G
  le : T ≤ D.subgroup
  factor : ∀ b : D.subgroup, ∃ (t : T) (u : D.U), b.val = t.val * u.val
  n : W → G
  normalizes : ∀ w (t : T), n w * t.val * (n w)⁻¹ ∈ T
  cover : ∀ x : G, ∃ (a b : D.subgroup) (w : W), x = a.val * n w * b.val
  X : ∀ i, E i → D.U
  generates : ∀ u : D.U, u ∈ Subgroup.closure {a | ∃ i y, a = X i y}
  simple : ∀ i, Multiplicative (E i) →* Abelianization D.U
  injective : ∀ i, Function.Injective (simple i)
  image : ∀ i y, Abelianization.of (X i y) = simple i (Multiplicative.ofAdd y)
  root : ∀ i, T → E i
  independent : ∀ i, ∃ t : T, root i t ≠ 1 ∧ ∀ j, j ≠ i → root j t = 1
  scale : ∀ i (t : T) y,
    t.val * (X i y).val * t.val⁻¹ = (X i (root i t * y)).val
  higher : ∀ w i, cs.length w < cs.length (w * cs.simple i) →
    (¬ ∃ j, w * cs.simple i * w⁻¹ = cs.simple j) →
    ∀ y, ∃ a : D.U, n w * (X i y).val * (n w)⁻¹ = a.val ∧ Abelianization.of a = 1
  θ : G ≃ₜ* G
  invol : Function.Involutive θ
  torus : ∀ t : T, θ t.val = t.val⁻¹
  s : B → G
  rankOne : ∀ i, s i ∈ Subgroup.closure
    ({a : G | ∃ y, a = (X i y).val} ∪ {a : G | ∃ y, a = θ (X i y).val})
  longest : Finset B → G
  generated : ∀ J : Finset B, longest J ∈ Subgroup.closure (s '' (J : Set B))
  lift : ∀ J, n (longestRep cs J) = (longest J)⁻¹ * longest Finset.univ
  reverse : ∀ J, θ (longest J) = (longest J)⁻¹
  /-- The Levi longest representative takes each pinned positive section
  to an opposite section, with equal simple character values. -/
  flip : ∀ J j, j ∈ J → ∀ y, ∃ k z,
    longest J * (X j y).val * (longest J)⁻¹ = θ (X k z).val⁻¹ ∧ D.χ (X k z) = D.χ (X j y)

/-- Deduce nontriviality on every simple section, construct the Bruhat
anti-involution and apply the double coset criterion. -/
def PinnedBruhatStatement : Prop :=
  ∀ {F : Type f} [Field F] [TopologicalSpace F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] [μ.IsMulRightInvariant]
    (D : WhittakerDatum F G) {B : Type b} [Fintype B]
    {W : Type w} [Group W] [Fintype W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (E : B → Type e) [∀ i, Field (E i)]
    (P : PinnedBruhat D cs E),
    (∀ i, ∃ y, D.χ (P.X i y) ≠ 1) ∧ RelevantCosets μ D.U D.χ

end Langlands.Endoscopy.Generic
