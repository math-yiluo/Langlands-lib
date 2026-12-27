import Langlands.Stabilization.Local.CompactSpectrum
import Langlands.Stabilization.Local.LeviPeak

/-! # Locality of the normalized discrete coefficient at arbitrary height -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Local.HeightFibre

open Spectral LeviPeak

/-- Finite linear relations on the height fibre pass to the coefficient.
In particular the height and frequency functions of an almost compact
test are independent of its compact representatives. -/
def Statement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    {D : AdelicTwist F G} (P : AdelicDiscreteModel D)
    (_ : CountedDiscreteSpectrum P.induction.hsmooth
      (canonicalL2RightAction F G centralSplitTorusCharacter P.induction.hG))
    (_ : ∀ l, CountedDiscreteSpectrum P.induction.hsmooth (P.family.source P.inputs l).ρ)
    (K : AdelicLevels F G) (V : Finset (FinitePlace F)) (j : Labels D K V),
    (∀ (X : P.A) (f : D.Test) {I : Type} [Fintype I] (z : I → ℂ) (v : I → D.Test),
      (∀ a, P.B.height a = X → f.val a = ∑ i, z i * (v i).val a) →
      P.atHeight K V j.1 j.2 f X = ∑ i, z i * P.atHeight K V j.1 j.2 (v i) X) ∧
    ∀ h k : Cut P, h.h = k.h → height h j = height k j ∧ frequency h j = frequency k j

end Langlands.Stabilization.Local.HeightFibre
