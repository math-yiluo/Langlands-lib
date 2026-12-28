import Langlands.Stabilization.Local.WeightedReal.InductionLimit
import Langlands.Stabilization.Local.WeightedReal.InducedMeasureClass

/-! # The real induced set and the unweighted orbital limit -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology Classical
open Langlands.GroupScheme Langlands.Endoscopy Langlands.GMFamily SimultaneousTransfer
open Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean
  NNReal RealInnerProductSpace

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- The unweighted limit uniquely specifies the regular measure. Its positive
classes are precisely the classes cutting the radical slice in nonempty open
sets, so the open-intersection test is independent of the parabolic whenever
the stated hypotheses hold with the same orbital data. -/
def InducedOpenOrbitStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (X : RealJData D R a) (p : rationalPoints M)
    (P : RealParabolic D) [IsAffineHom P.U.X.hom] [IsAffine P.U.X.left]
    [LocallyOfFiniteType P.U.X.hom]
    (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p))
    [dg.IsHaarMeasure] [dh.IsHaarMeasure] [dh.IsMulRightInvariant]
    (dM : Measure (rationalPoints M)) [dM.IsHaarMeasure]
    (du : Measure (rationalPoints P.U)) [du.IsHaarMeasure]
    (dk : Measure X.A.K) [dk.IsHaarMeasure]
    (dq : Measure (LeftQuotient (X.neutral p))) : Prop :=
  let T := (restrictedRoots a R).erase 0
  let i := rationalPoints.map (P.radical ≫ P.incl)
  let j := rationalPoints.map D.j
  let I := Lie.targetMapLinear (P.radical ≫ P.incl) ℝ
  let F := fun H => Lie.targetMapLinear (G.innerIso (j (X.exp H))).hom ℝ
  let W := fun β : T => ⨅ H, LinearMap.ker ((F H) ∘ₗ I - Real.exp ⟪β.val, H⟫ • I)
  let O := cosetOrbit (rationalTwist τ) p (X.neutral_le p)
  let B := rationalTwist θ
  let m := (X.measures p).orbit dg dh
  let S := fun u => j p * i u * D.z
  let C := fun y => Set.range fun g => B.conj g y
  let A := fun y => {u | S u ∈ C y}
  let lim := fun dm : Measure (rationalPoints G) =>
    ∀ f : CompactlySupportedContinuousMap (rationalPoints G) ℝ,
      let Y := fun H => weightedOrbit B (D.point (X.exp H * p)) (X.perturbation_le p H) 1
        (fun x => (f x : ℂ))
      (∀ᶠ H in regularApproach R a, Integrable (Y H) m.ν) ∧
      Tendsto (fun H => (realDiscriminantRoot θ (D.point (X.exp H * p)) : ℂ) *
        ∫ q, Y H q ∂m.ν) (regularApproach R a) (𝓝 ((∫ x, f x ∂dm : ℝ) : ℂ))
  (⨆ β, W β) = ⊤ →
  IsCompatible (X.neutral p) dM dh dq → IsFiniteMeasureOnCompacts (dq.map O) →
  dg = (dM.prod (du.prod dk)).map (fun t => j t.1 * (i t.2.1 * t.2.2.val)) →
  ∃ dm : Measure (rationalPoints G), dm.Regular ∧ lim dm ∧
    (∀ dm' : Measure (rationalPoints G), dm'.Regular → lim dm' → dm' = dm) ∧
    dm ≠ 0 ∧ (∀ g, MeasurePreserving (B.conj g) dm dm) ∧
    (∀ y, dm (C y) ≠ 0 ↔ (A y).Nonempty ∧ IsOpen (A y)) ∧
    ∃ (Z : Type) (_ : Fintype Z) (v : Z → rationalPoints P.U),
      (∀ y, (A y).Nonempty ∧ IsOpen (A y) ↔ ∃ l, C y = C (S (v l))) ∧
      (∀ᵐ x ∂dm, ∃ l, x ∈ C (S (v l))) ∧
      ∀ s : Set (rationalPoints G), MeasurableSet s → (dm s = 0 ↔
        ∀ l, ∀ᵐ g ∂dg, B.conj g (S (v l)) ∉ s)

#check InducedOpenOrbitStatement

end Langlands.Stabilization.Local.WeightedReal
