import Langlands.Endoscopy.MW.KLevi

/-! # Descent of a parabolic pair across real components -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Stabilization.Geometric

namespace Langlands.Endoscopy.MW

/-- A corrected identification pulls a real pair back to a real pair precisely
when the correction of the projected frame cocycle takes values in the Levi. -/
def KPairDescentStatement : Prop :=
  ∀ (K : KSpace) (i j : K.family.Index) (P : K.Pair i) (g : K.GeomPoints i),
    (∃ Q : K.Pair j, K.Matches i j P Q g) ↔
      ∀ σ : Gamma, g * (K.family.component i).project (K.frame.u i j σ) * (galArrow σ ≫ g)⁻¹ ∈
        (SubgroupFunctor.range P.m).carrier (barSpec ℝ)

end Langlands.Endoscopy.MW
