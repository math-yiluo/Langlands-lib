import Langlands.Stabilization.Local.WeightedReal.ParabolicInduction
import Langlands.Stabilization.Local.WeightedReal.RealOrbitalPairing
import Langlands.Stabilization.Local.WeightedReal.FaceIntegral

/-! # Real parabolic substitution with the character and weights -/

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

/-- The regular substitution retaining both the quotient and its weights.
The inverse coordinate is indexed by the unperturbed Levi orbit. -/
def WeightedParabolicStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E}
    [MeasurableSpace E] [BorelSpace E] (X : RealJData D R a) (p : rationalPoints M)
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
  let m := (X.measures p).orbit dg dh
  let ρ := (dq.prod du).prod dk
  let Y := fun H => D.point (X.exp H * p)
  let S := fun t : (LeftQuotient (X.neutral p) × rationalPoints P.U) × X.A.K =>
    ((O t.1.1, t.1.2), t.2)
  (⨆ β, W β) = ⊤ → IsCompatible (X.neutral p) dM dh dq →
  dg = (dM.prod (du.prod dk)).map (fun t => j t.1 * (i t.2.1 * t.2.2.val)) →
  (∀ (w : rationalPoints G →* ℂˣ) u, w (i u) = 1) ∧
  ∃ (α : P.U ≅ P.U) (c : a → ℝ≥0),
    α.hom ≫ P.radical ≫ P.incl = (P.radical ≫ P.incl) ≫ (adjointAt θ (D.point p)).hom ∧
    Tendsto (fun H => realDiscriminantRoot θ (Y H) * (c H : ℝ)) (regularApproach R a)
      (𝓝 (realDiscriminantRoot τ p * Real.sqrt |(Lie.targetMapLinear α.hom ℝ).det| *
        |(Lie.targetMapLinear P.action.hom ℝ).det⁻¹|)) ∧
    ∀ᶠ H in regularApproach R a, 0 < c H ∧
      ∃ (N : rationalPoints M × rationalPoints P.U → rationalPoints P.U)
        (Φ : (LeftQuotient (X.neutral p) × rationalPoints P.U) × X.A.K →
          LeftQuotient (D.stabilizer (X.C p))),
        Measurable N ∧ Measurable Φ ∧ m.ν = c H • ρ.map Φ ∧
        (∀ q, Function.Bijective (fun u => N (O q, u))) ∧
        (∀ x u k,
          let q := leftQuotientMap (X.neutral p) x
          Φ ((q, u), k) = leftQuotientMap _ (j x * (i (N (O q, u)) * k.val))) ∧
        ∀ (w : rationalPoints G →* ℂˣ) (f : rationalPoints G → ℂ) t,
          let g := i (N (O t.1.1, t.1.2))
          let χ := weightedOrbit (rationalTwist τ) p (X.neutral_le p) (w.comp j) (fun _ => 1)
          let v := χ t.1.1 * (w t.2.val : ℂ) * f (P.inductionPoint X.A.K (X.exp H) (S t))
          (∀ L, X.density w p f H L (Φ t) = v * (X.weight L g : ℂ)) ∧
          ∀ Q, X.arthurFaceDensity w p f H Q (Φ t) = v * X.arthurFaceWeight p H Q.val g

#check WeightedParabolicStatement

end Langlands.Stabilization.Local.WeightedReal
