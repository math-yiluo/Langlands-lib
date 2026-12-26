import Langlands.Stabilization.Local.CompactSpectrum
import Langlands.Stabilization.Local.HeightModulation
import Langlands.Stabilization.Local.LeviPeak

/-! # Fourier sums for the ambient discrete trace -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj FourierTransform
open Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Local.AmbientFourier

open Spectral
universe v w

/-- The compact ambient term of X.7.2, both at fixed infinitesimal
character and after summing over all infinitesimal characters. -/
def Statement : Prop :=
  HeightModulation.Statement.{v,w} → CompactSpectrum.Statement →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} (P : AdelicDiscreteModel D)
    (_ : CountedDiscreteSpectrum P.induction.hsmooth
      (canonicalL2RightAction F G centralSplitTorusCharacter P.induction.hG))
    (_ : ∀ l, CountedDiscreteSpectrum P.induction.hsmooth (P.family.source P.inputs l).ρ)
    {K : AdelicLevels F G} {ram : Finset (FinitePlace F)} {I : Type w}
    (S : AdelicSpectrum.{v,w} D K ram I) (N : AdelicSpectralNorms D) (d : I → ℂ),
    P.Realizes K S N d → ∀ (V : Finset (FinitePlace F)) (g : P.A → D.Test),
    ram ⊆ V → LeviPeak.Twists P g → IsUnitOff K.L V (g 0).val →
    let J := CanonicalInfinitesimalCharacter F G D.smooth × K.Character V
    (∀ ν, Continuous (fun p => S.traceAt d ν (g p)) ∧
      Integrable (fun p => S.traceAt d ν (g p)) ∧
      ∀ X, HasSum (fun c => P.atHeight K V ν c (g 0) X)
        (𝓕⁻ (fun p => S.traceAt d ν (g p)) X)) ∧
    Integrable (fun p => ∑' ν, ‖S.traceAt d ν (g p)‖) ∧
    Continuous (fun p => S.trace d (g p)) ∧ Integrable (fun p => S.trace d (g p)) ∧
    ∀ X, HasSum (fun j : J => P.atHeight K V j.1 j.2 (g 0) X)
      (𝓕⁻ (fun p => S.trace d (g p)) X)

end Langlands.Stabilization.Local.AmbientFourier
