import Langlands.Endoscopy.LieTrace.ChamberCones

/-! # Testing a chamber hull by the inequalities near its boundary -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open GMFamily ChamberCones
open scoped RealInnerProductSpace
universe u v w

/-- The displacement coordinates tested in one chamber give the hull.
In a finer obtuse system, only inequalities with small inner-product
slack need to be evaluated exactly. -/
def ChamberBoundaryStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {Y : Finset E → a}, IsPositiveOrthogonalSet R a Y →
    (∀ Q : parabolics R a, ∀ i : simpleRoots a Q.val, 0 ≤ ⟪(i.val : E), (point Y Q : E)⟫) →
    ∀ (P : parabolics R a) (z : relativeSpace R a), (∀ α ∈ P.val, 0 ≤ ⟪α, (z : E)⟫) →
    let x := (chamberBasis hR ha P.property).equivFun (point Y P - z)
    (z ∈ convexHull ℝ (Set.range (point (R := R) Y)) ↔ ∀ i, 0 ≤ x i) ∧
    ∀ {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      {J : Type w} [Fintype J] (b : J → V), LinearIndependent ℝ b →
    (∀ i j, i ≠ j → ⟪b i, b j⟫ ≤ 0) → ∀ (c s : J → ℝ) (δ : ℝ), 0 ≤ δ →
    (∀ i, ∃ j, c j = x i) → (∀ j, c j - δ ≤ s j) →
    (∀ j, (s j = c j ∧ ∃ i, c j = x i) ∨ δ * ⟪b j, b j⟫ ≤ ⟪b j, ∑ k, c k • b k⟫) →
    (z ∈ convexHull ℝ (Set.range (point (R := R) Y)) ↔ ∀ j, 0 ≤ s j)

end Langlands.Endoscopy.LieTrace
