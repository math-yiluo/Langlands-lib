import Langlands.Stabilization.Local.WeightedReal.ParabolicInduction
import Langlands.Stabilization.Local.WeightedReal.RealOrbitalPairing
import Langlands.Endoscopy.SimultaneousTransfer.OrbitRestriction
import Langlands.Analysis.Local.QuotientProductPushforward

/-! # Reduction of the ordinary induced limit to a radical Jacobian -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open Langlands.GroupScheme Langlands.Endoscopy Langlands.QuotientIntegration SimultaneousTransfer
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean NNReal

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- Arthur (6.6) from the ambient Iwasawa formula, local finiteness of the
Levi orbital measure and a normalized radical change of variables. -/
def ParabolicLimitStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (X : RealJData D R a) (p : rationalPoints M)
    (P : RealParabolic D) [IsAffine P.U.X.left] [LocallyOfFiniteType P.U.X.hom]
    (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p))
    [dg.IsHaarMeasure] [dh.IsHaarMeasure] [dh.IsMulRightInvariant]
    (dM : Measure (rationalPoints M)) [dM.IsHaarMeasure]
    (du : Measure (rationalPoints P.U)) [du.IsHaarMeasure]
    (dk : Measure X.A.K) [dk.IsHaarMeasure]
    (dq : Measure (LeftQuotient (X.neutral p))) (c : a → ℝ≥0) (b : ℝ≥0) : Prop :=
  let B := rationalTwist θ
  let O := cosetOrbit (rationalTwist τ) p (X.neutral_le p)
  let i := rationalPoints.map (P.radical ≫ P.incl)
  let j := rationalPoints.map D.j
  let m := (X.measures p).orbit dg dh
  let d := fun H => realDiscriminantRoot θ (D.point (X.exp H * p))
  let ρ := ((dq.map O).prod du).prod dk
  let ψ := P.inductionPoint X.A.K
  let dm := b • ρ.map (ψ 1)
  IsCompatible (X.neutral p) dM dh dq → IsFiniteMeasureOnCompacts (dq.map O) →
  dg = (dM.prod (du.prod dk)).map (fun t => j t.1 * (i t.2.1 * t.2.2.val)) →
  (∀ᶠ H in regularApproach R a, ∀ q,
    du.map (fun n => B.conj (i n) (D.point (X.exp H * O q))) =
      c H • du.map (fun n => j (X.exp H * O q) * i n * D.z)) →
  Tendsto (fun H => d H * (c H : ℝ)) (regularApproach R a) (𝓝 (b : ℝ)) →
  dm.Regular ∧
  (∀ᶠ H in regularApproach R a,
    m.ν.map (cosetOrbit B (D.point (X.exp H * p)) (X.perturbation_le p H)) =
      c H • ρ.map (ψ (X.exp H))) ∧
  ∀ f : CompactlySupportedContinuousMap (rationalPoints G) ℝ,
    let F := fun H => weightedOrbit B (D.point (X.exp H * p)) (X.perturbation_le p H) 1
      (fun x => (f x : ℂ))
    (∀ᶠ H in regularApproach R a, Integrable (F H) m.ν) ∧
    Tendsto (fun H => (d H : ℂ) * ∫ q, F H q ∂m.ν)
      (regularApproach R a) (𝓝 ((∫ x, f x ∂dm : ℝ) : ℂ))

#check ParabolicLimitStatement

end Langlands.Stabilization.Local.WeightedReal
