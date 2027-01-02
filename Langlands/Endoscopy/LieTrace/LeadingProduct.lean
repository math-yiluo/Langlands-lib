import Langlands.Endoscopy.LieTrace.NormBoundary
import Langlands.Endoscopy.LieTrace.ProjectiveHeight

/-! # A bounded correction and two parabolic actions on a leading matrix -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open Matrix HarishChandraSchwartz
universe u v

/-- The logarithm of a scalar norm after removing the determinant contribution. -/
def normalizedLog {F : Type u} [NormedField F] {ι : Type v} [Fintype ι] [DecidableEq ι]
    (X : GL ι F) (a : F) : ℝ := Real.log ‖a‖ - meanLogDet X

/-- The torus element is written as a bounded correction `B` times `S`.
The two outside factors act by scalars on the projector up to integral matrices. -/
def LeadingProductStatement : Prop :=
  ∀ {F : Type u} [NormedField F] [IsUltrametricDist F]
    {ι : Type v} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (P : Matrix ι ι F), P ≠ 0 → P * P = P →
    ∀ (B S : GL ι F) (r : F) (D g : ℝ), r ≠ 0 → 0 ≤ D → 0 ≤ g →
      glNorm B ≤ Real.exp D → entryNorm (S.val - r • P) ≤ ‖r‖ * Real.exp (D - g) →
      let T := B * S
      entryNorm T.val ≤ Real.exp (Real.log ‖r‖ + Real.log (entryNorm P) + 2 * D) ∧
      ∀ (X Y k l : GL ι F) (a b c : F),
        glNorm X ≤ Real.exp D → glNorm Y ≤ Real.exp D → glNorm k ≤ 1 → glNorm l ≤ 1 →
        X.val * P = a • (k.val * P) → P * Y.val = b • (P * l.val) → B.val * P = c • P →
        let H := Real.log (entryNorm P) + normalizedLog X a + normalizedLog B c +
          normalizedLog S r + normalizedLog Y b
        let L := H + meanLogDet (X * T * Y)
        entryNorm T.val ≤ Real.exp (L + 5 * D) ∧
        HasLeadingMatrix X T Y L (L + 5 * D - g) ∧
        (7 * D < g → projectiveHeight (X * T * Y) = H)

end Langlands.Endoscopy.LieTrace
