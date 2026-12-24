import Langlands.Stabilization.Spectral.TraceCriterion
import Langlands.GroupScheme.Rational.CentralMaximalSplitParabolic

/-! # Separation for a central maximal split torus -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Spectral

universe u z

/-- When a maximal split torus is central the proper family can be taken empty.
Every label then satisfies separation with zero proper contribution. -/
def CentralSplitSeparationStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A]
    {D : InductionData F G} {B : Datum D.hG A}
    {Z : CommGroupScheme (Spec (CommRingCat.of F))} {i : Z.toGrp ⟶ G},
    IsMaximalSplitTorus i → IsCentral i → LeviHeight.IsGeometricTwist B.θ → Continuous B.ω →
    (∀ x ∈ AdelicGroupPoints.rationalSubgroup F G, B.ω x = 1) →
    ∃ (R : ProperFamily D B Empty) (h : ProperInputs.{0}) (m : Fintype Empty)
      (n : ∀ l, Fintype (RegularClass (R.levi l))),
    letI := m
    letI := n
    SeparatesAtEveryLabel.{u,0,z} R h ∧
    ∀ (S : Slice B) (s : Label F G D.hsmooth) (L : AdelicLevels F G)
      (V : Finset (Langlands.Global.FinitePlace F)) {k : AdelicGroupPoints F G → ℂ}
      (hk : Integrable k S.measure), R.orbitSum h S s L.L V hk = 0

end Langlands.Stabilization.Spectral
