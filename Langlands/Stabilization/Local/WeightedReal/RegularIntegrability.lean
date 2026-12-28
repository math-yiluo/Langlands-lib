import Langlands.Stabilization.Local.WeightedReal.FaceIntegral
import Langlands.Stabilization.Local.WeightedReal.ParabolicInduction
import Langlands.Stabilization.Local.WeightedReal.RealOrbitalPairing

/-! # Absolute estimates at fixed regular real perturbations -/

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

/-- Local finiteness of the regular orbital images and estimates on both
kinds of weighted densities. The constants may depend on the parameter. -/
def RegularIntegrabilityStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} [MeasurableSpace E] [BorelSpace E]
    (X : RealJData D R a) (p : rationalPoints M)
    (S : ↥(parabolics R a)) [IsAffineHom (X.A.par S).U.X.hom] [IsAffine (X.A.par S).U.X.left]
    [LocallyOfFiniteType (X.A.par S).U.X.hom]
    (dg : Measure (rationalPoints G)) (dh : Measure (X.neutral p))
    [dg.IsHaarMeasure] [dh.IsHaarMeasure] [dh.IsMulRightInvariant]
    (dM : Measure (rationalPoints M)) [dM.IsHaarMeasure]
    (du : Measure (rationalPoints (X.A.par S).U)) [du.IsHaarMeasure]
    (dk : Measure X.A.K) [dk.IsHaarMeasure]
    (dq : Measure (LeftQuotient (X.neutral p))) : Prop :=
  let P := X.A.par S
  let T := (restrictedRoots a R).erase 0
  let i := rationalPoints.map (P.radical ≫ P.incl)
  let j := rationalPoints.map D.j
  let I := Lie.targetMapLinear (P.radical ≫ P.incl) ℝ
  let F := fun H => Lie.targetMapLinear (G.innerIso (j (X.exp H))).hom ℝ
  let W := fun β : T => ⨅ H, LinearMap.ker ((F H) ∘ₗ I - Real.exp ⟪β.val, H⟫ • I)
  let O := cosetOrbit (rationalTwist τ) p (X.neutral_le p)
  let B := rationalTwist θ
  let m := (X.measures p).orbit dg dh
  let Est := fun (K : Set (rationalPoints G))
      (d : (rationalPoints G → ℂ) → LeftQuotient (D.stabilizer (X.C p)) → ℂ) =>
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : rationalPoints G → ℂ) (b : ℝ), Continuous f →
      tsupport f ⊆ K → (∀ g, ‖f g‖ ≤ b) →
      Integrable (d f) m.ν ∧ (∫ q, ‖d f q‖ ∂m.ν) ≤ C * b
  (⨆ β, W β) = ⊤ →
  IsCompatible (X.neutral p) dM dh dq → IsFiniteMeasureOnCompacts (dq.map O) →
  dg = (dM.prod (du.prod dk)).map (fun t => j t.1 * (i t.2.1 * t.2.2.val)) →
  ∀ᶠ H in regularApproach R a,
    (m.ν.map (cosetOrbit B (D.point (X.exp H * p)) (X.perturbation_le p H))).Regular ∧
    ∀ w : rationalPoints G →* ℂˣ, Continuous (fun g => (w g : ℂ)) →
      (∀ x, ‖(w (j x) : ℂ)‖ = 1) → ∀ K : Set (rationalPoints G), IsCompact K →
      (∀ L : leviSpaces R a, Est K (fun f => X.density w p f H L)) ∧
      (∀ Q : faces R a, Est K (fun f => X.arthurFaceDensity w p f H Q))

#check RegularIntegrabilityStatement

end Langlands.Stabilization.Local.WeightedReal
