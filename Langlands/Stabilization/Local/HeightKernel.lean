import Langlands.Stabilization.Local.HeightFibre
import Langlands.TraceFormula.TwistedOrbital
import Langlands.Endoscopy.Transfer.Orbital

/-! # Compact cuts in the twisted kernel and on orbital integrals -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj RealInnerProductSpace FourierTransform
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.Endoscopy Langlands.Endoscopy.SimultaneousTransfer
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

namespace Langlands.Stabilization.Local.HeightKernel

open Spectral LeviPeak

/-- A compact representative at a fixed height suffices both in the
geometric kernel at that difference of heights and in the discrete
coefficient. The diagonal corresponds to height zero. -/
def Statement : Prop :=
  HeightFibre.Statement →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} (P : AdelicDiscreteModel D) (h : Cut P),
    let Γ := AdelicGroupPoints.rationalSubgroup F G
    let θ := P.B.θ
    let ω := Circle.toUnits.comp D.omega
    let B := TwistedSpace.ofAut θ
    Continuous h.h ∧
    (∀ U V : Set (AdelicGroupPoints F G), IsCompact U → IsCompact V →
      {r : Γ | ∃ x ∈ U, ∃ y ∈ V, h.h (x⁻¹ * r.val * θ y) ≠ 0}.Finite) ∧
    Continuous (Function.uncurry (twistedKernel Γ θ h.h)) ∧
    (∀ r : Γ, P.B.height r.val = 0) ∧
    (∀ x, twistedKernel Γ θ h.h x x = twistedKernel Γ θ (h.test 0).val x x) ∧
    ∀ (X : P.A) (f : D.Test), (∀ a, P.B.height a = X → f.val a = h.h a) →
    (∀ x y, P.B.height y - P.B.height x = X →
      twistedKernel Γ θ h.h x y = twistedKernel Γ θ f.val x y ∧
      ∀ p, twistedKernel Γ θ (P.B.test f.val p) x y =
        (centralDeterminant P.B.θa : ℂ)⁻¹ * (𝐞 (-⟪X, p⟫) : ℂ) * twistedKernel Γ θ h.h x y) ∧
    (∀ δ, P.B.height δ = X → ∀ (H : Subgroup (AdelicGroupPoints F G)) (e : H ≤ B.centralizer δ),
      weightedOrbit B δ e ω h.h = weightedOrbit B δ e ω f.val ∧
      ∀ (dg : Measure (AdelicGroupPoints F G)) [dg.IsHaarMeasure] (m : OrbitMeasure dg H),
        orbital B δ e m ω h.h = orbital B δ e m ω f.val) ∧
    ∀ (_ : CountedDiscreteSpectrum P.induction.hsmooth
      (canonicalL2RightAction F G centralSplitTorusCharacter P.induction.hG))
      (_ : ∀ l, CountedDiscreteSpectrum P.induction.hsmooth (P.family.source P.inputs l).ρ)
      (K : AdelicLevels F G) (V : Finset (FinitePlace F)) (j : Labels D K V),
      P.atHeight K V j.1 j.2 f X = height h j X

end Langlands.Stabilization.Local.HeightKernel
