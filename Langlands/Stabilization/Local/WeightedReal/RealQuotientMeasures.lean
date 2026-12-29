import Langlands.Stabilization.Local.WeightedReal.OrbitalIntegral

/-! # Quotient measures at arbitrary real twisted Levi points -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.Endoscopy Langlands.QuotientIntegration SimultaneousTransfer
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- Existence of a centralizer model, and simultaneous availability of the
ambient and Levi Weil measures for any model and the same subgroup Haar. -/
def RealQuotientMeasuresStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    (_P : RealParabolic D) (p : rationalPoints M) : Prop :=
  Nonempty (RealCentralizer τ p) ∧
  ∀ C : RealCentralizer τ p, Nonempty (RealOrbitMeasures D C) ∧
    ∀ (dM : Measure (rationalPoints M)) (dh : Measure (neutralPoints C.i))
      [dM.IsHaarMeasure] [dh.IsHaarMeasure],
      dM.IsMulRightInvariant ∧ ∃ _hr : dh.IsMulRightInvariant,
        CompatibleMeasureExists (neutralPoints C.i) dM dh

#check RealQuotientMeasuresStatement

end Langlands.Stabilization.Local.WeightedReal
