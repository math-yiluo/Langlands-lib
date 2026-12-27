import Langlands.Endoscopy.Archimedean.ImageParabolic

/-! # Changing the chamber when an automorphism moves the Levi -/

noncomputable section
open Langlands.RealReductive

namespace Langlands.Endoscopy.Archimedean.Induction

universe d u

variable {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- A regular point of the split part, specifying a chamber at the same Levi. -/
structure ChamberPoint (Q : ParabolicPair R) where
  point : Q.splitPart
  regular : ∀ Y ∈ R.lieAlgebra, (point : 𝔸) * Y = Y * point →
    ∀ H ∈ Q.splitPart, H * Y = Y * H

/-- Replace only the regular element, retaining the full Levi and its split part. -/
def ChamberPoint.pair {Q : ParabolicPair R} (c : ChamberPoint Q) : ParabolicPair R :=
  { Q with regular := c.point, regular_mem := c.point.property, regular_spec := c.regular }

/-- When a compatible automorphism carries one Levi to another and preserves
the split centre, it identifies the split parts and transports the source
parabolic to a chamber of the target Levi. -/
def MoveParabolicStatement : Prop :=
  ∀ {𝔸 : Type d} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup 𝔸 G} (P Q : ParabolicPair R)
    (a : G ≃* G) (φ : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra),
    Continuous a → Continuous a.symm →
    (∀ x, a (R.exp x) = R.exp (φ x)) →
    (∀ Z ∈ R.lieSplitComponent, φ Z ∈ R.lieSplitComponent) →
    (∀ g, a g ∈ Q.leviSubgroup ↔ g ∈ P.leviSubgroup) →
    ∃ (A : P.splitPart ≃ₗ[ℝ] Q.splitPart) (c : ChamberPoint Q),
      (∀ Y, φ (P.splitLieMap Y) = Q.splitLieMap (A Y)) ∧
      c.point = A P.regularElement ∧
      (∀ g, a g ∈ c.pair.nilradicalSubgroup ↔ g ∈ P.nilradicalSubgroup) ∧
      (∀ g, a g ∈ c.pair.inducingSubgroup ↔ g ∈ P.inducingSubgroup)

end Langlands.Endoscopy.Archimedean.Induction
