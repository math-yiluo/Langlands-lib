import Langlands.Endoscopy.Generic.WhittakerCosets
import Langlands.Group.RelativeWeylIndexing

/-! # A Bruhat criterion for the Whittaker double coset calculation -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Group.RelativeWeylIndexing MeasureTheory
universe g b w e

/-- Data for Bruhat cells `U t n(w) U`. The simple coordinates can have
different coefficient fields. Only the character on the simple quotient
needs to be additive, so the sections need not be group homomorphisms. -/
structure WhittakerBruhat {G : Type g} [Group G] [TopologicalSpace G]
    (U : Subgroup G) (χ : U →* ℂˣ) {B : Type b} [Fintype B]
    {W : Type w} [Group W] [Fintype W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (E : B → Type e) [∀ i, Field (E i)] where
  T : Subgroup G
  n : W → G
  cells : ∀ x : G, ∃ (u v : U) (t : T) (w : W), x = u.val * (t.val * n w) * v.val
  X : ∀ i, E i → U
  add : ∀ i y z, χ (X i (y + z)) = χ (X i y) * χ (X i z)
  generic : ∀ i, ∃ y, χ (X i y) ≠ 1
  root : ∀ i, T → E i
  scale : ∀ i (t : T) y, ∃ a : U, t.val * (X i y).val = a.val * t.val ∧
    χ a = χ (X i (root i t * y))
  /-- A positive nonsimple image contributes trivially to the character
  after any torus conjugation. -/
  nonsimple : ∀ w i, cs.length w < cs.length (w * cs.simple i) →
    (¬ ∃ j, w * cs.simple i * w⁻¹ = cs.simple j) →
    ∀ (t : T) y, ∃ a : U, t.val * n w * (X i y).val = a.val * (t.val * n w) ∧ χ a = 1
  /-- The normalized longest quotient lifts transport the simple
  characters of the corresponding Levi. -/
  transport : ∀ J j, j ∈ J → ∀ y, ∃ b : U,
    n (longestRep cs J) * b.val = (X j y).val * n (longestRep cs J) ∧ χ b = χ (X j y)
  s : B → G
  central : ∀ j (t : T), root j t = 1 → s j * t.val = t.val * s j
  longest : Finset B → G
  generated : ∀ J : Finset B, longest J ∈ Subgroup.closure (s '' (J : Set B))
  lift : ∀ J, n (longestRep cs J) = (longest J)⁻¹ * longest Finset.univ
  τ : G ≃ₜ G
  invol : Function.Involutive τ
  anti : ∀ a b, τ (a * b) = τ b * τ a
  preserve : ∀ a : U, ∃ b : U, b.val = τ a.val ∧ χ b = χ a
  torus : ∀ t : T, τ t.val = (longest Finset.univ)⁻¹ * t.val * longest Finset.univ
  opposition : ∀ J, τ (longest J) =
    (longest Finset.univ)⁻¹ * longest J * longest Finset.univ

/-- The root and lift calculations suffice for the distribution criterion,
including preservation of a two-sided regular Haar measure. -/
def WhittakerBruhatStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] [μ.IsMulRightInvariant]
    (U : Subgroup G) (χ : U →* ℂˣ) {B : Type b} [Fintype B]
    {W : Type w} [Group W] [Fintype W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (E : B → Type e) [∀ i, Field (E i)],
    WhittakerBruhat U χ cs E → RelevantCosets μ U χ

end Langlands.Endoscopy.Generic
