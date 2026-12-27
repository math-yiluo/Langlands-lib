import Langlands.Stabilization.Local.WeightedReal.Equisingular
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Regular

/-! # Parabolic induction of locally finite real measures -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open Langlands.GroupScheme Langlands.Endoscopy Langlands.AlgebraicGeometry.PointTopology
open SimultaneousTransfer
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Use Levi-first coordinates and right twisted conjugation by the compact factor.
The variable `s` translates the Levi measure before induction. -/
def RealParabolic.inductionPoint
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} (P : RealParabolic D) (K : Subgroup (rationalPoints G))
    (s : rationalPoints M) (t : (rationalPoints M × rationalPoints P.U) × K) : rationalPoints G :=
  (rationalTwist θ).conj t.2.val (rationalPoints.map D.j (s * t.1.1) *
    rationalPoints.map (P.radical ≫ P.incl) t.1.2 * D.z)

/-- Properness with parameters and continuity of the final multiple integral in
Arthur (6.6) for any Levi measure finite on compact sets. -/
def ParabolicInductionStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    (P : RealParabolic D) [IsAffine P.U.X.left] [LocallyOfFiniteType P.U.X.hom]
    (K : Subgroup (rationalPoints G))
    (dm : Measure (rationalPoints M)) [IsFiniteMeasureOnCompacts dm]
    (du : Measure (rationalPoints P.U)) [du.IsHaarMeasure]
    (dk : Measure K) [dk.IsHaarMeasure] : Prop :=
  let ψ := P.inductionPoint K
  let m := (dm.prod du).prod dk
  IsCompact (K : Set (rationalPoints G)) →
  IsClosedEmbedding (fun t : rationalPoints M × rationalPoints P.U =>
    rationalPoints.map D.j t.1 * rationalPoints.map (P.radical ≫ P.incl) t.2) ∧
  IsProperMap (fun x => (x.1, ψ x.1 x.2) :
    rationalPoints M × ((rationalPoints M × rationalPoints P.U) × K) →
      rationalPoints M × rationalPoints G) ∧
  (∀ s, IsProperMap (ψ s) ∧ (m.map (ψ s)).Regular) ∧
  ∀ f : CompactlySupportedContinuousMap (rationalPoints G) ℝ,
    (∀ s, Integrable (fun t => f (ψ s t)) m ∧
      (∫ x, f x ∂m.map (ψ s)) = ∫ t, f (ψ s t) ∂m) ∧
    Continuous (fun s => ∫ t, f (ψ s t) ∂m)

#check ParabolicInductionStatement

end Langlands.Stabilization.Local.WeightedReal
