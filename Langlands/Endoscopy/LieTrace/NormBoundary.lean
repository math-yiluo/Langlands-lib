import Langlands.Endoscopy.LieTrace.ChamberBoundary
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.Height

/-! # A nonarchimedean matrix test for a displaced chamber hull -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open GMFamily ChamberCones HarishChandraSchwartz Matrix
open scoped RealInnerProductSpace
universe u v w z

/-- A leading matrix with scalar actions up to integral changes of basis on
its two sides. The remainder is a finite sum of blocks of log size at most `B`. -/
def HasLeadingMatrix {F : Type z} [NormedField F] {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (X T Y : GL ι F) (L B : ℝ) : Prop :=
  ∃ (P : Matrix ι ι F) (r a b : F) (k l : GL ι F) (m : ℕ) (N : Fin m → Matrix ι ι F),
    glNorm k ≤ 1 ∧ glNorm l ≤ 1 ∧
    (X.val * P = a • (k.val * P)) ∧ (P * Y.val = b • (P * l.val)) ∧
    ‖r‖ * (‖a‖ * (‖b‖ * entryNorm P)) = Real.exp L ∧
    T.val = r • P + ∑ i, N i ∧ (∀ i, entryNorm (N i) ≤ Real.exp B)

/-- Sufficient matrix and depth estimates for exact agreement of a simultaneous
norm cutoff with a closed chamber hull. -/
def NormBoundaryStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {Y : Finset E → a}, IsPositiveOrthogonalSet R a Y →
    (∀ Q : parabolics R a, ∀ i : simpleRoots a Q.val, 0 ≤ ⟪(i.val : E), (point Y Q : E)⟫) →
    ∀ (P : parabolics R a) (z : relativeSpace R a), (∀ α ∈ P.val, 0 ≤ ⟪α, (z : E)⟫) →
    let x := (chamberBasis hR ha P.property).equivFun (point Y P - z)
    ∀ {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      {J : Type w} [Fintype J] (b : J → V), LinearIndependent ℝ b →
    (∀ i j, i ≠ j → ⟪b i, b j⟫ ≤ 0) → ∀ (Z : V) (c t u g : J → ℝ) (D δ : ℝ),
    0 ≤ D → 0 ≤ δ → (∀ i, ∃ j, c j = x i) →
    (∀ j, 0 < u j ∧ 0 < g j ∧ 3 * D ≤ u j * δ) →
    (∀ j, δ * ⟪b j, b j⟫ + 3 * D / g j ≤ ⟪b j, Z + ∑ k, c k • b k⟫) →
    ∀ {F : Type z} [NormedField F] [IsUltrametricDist F] (n : J → ℕ)
      (A T B : ∀ j, GL (Fin (n j + 1)) F),
    (∀ j, entryNorm (A j).val ≤ Real.exp D ∧ entryNorm (B j).val ≤ Real.exp D ∧
      entryNorm (T j).val ≤ Real.exp (t j - u j * c j + D)) →
    (∀ j, 3 * D < g j * ⟪b j, Z⟫ → (∃ i, c j = x i) ∧
      HasLeadingMatrix (A j) (T j) (B j) (t j - u j * c j)
        (t j - u j * c j + D - g j * ⟪b j, Z⟫)) →
    (z ∈ convexHull ℝ (Set.range (point (R := R) Y)) ↔
      ∀ j, entryNorm ((A j * T j * B j).val) ≤ Real.exp (t j))

end Langlands.Endoscopy.LieTrace
