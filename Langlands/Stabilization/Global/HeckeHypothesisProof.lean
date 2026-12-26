import Langlands.Stabilization.Global.HeckeHypothesis

/-! # Proof of twisted stabilization at each radius from the spectral identity on pairs -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Endoscopy.Global Langlands.Endoscopy.TransferFactor.Global

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral HeckeRegroup HeckeOrigin
open Spectral.AdelicTwist.Stability

universe r u v w

/-- The MW spectral identity on pairs identifies the coefficients, the
distribution and the pair traces, and yields twisted stabilization on the
Hecke space together with the radius and pair comparisons on every test. -/
theorem heckeHypothesis : HeckeHypothesisStatement.{r,u,v,w} := by
  intro L F _ _ X _ _ K ram SpecIndex T S Index D₀ D B P C M r₀ N d I R ε hε hOC hinv hIn hAdm
    hExp hM hLev hB hSize hspec
  -- The split centre has trivial fixed height, and the comparison is cofinal.
  have origin := L.origin C M r₀ S N d hinv hM
  have : Subsingleton M.A := origin.1
  have hCof := origin.2.2 I hLev
  -- X.5.9 and X.5.11: the coefficients and the pair traces.
  have ident := L.identity B M N d hM hB P.full
  have hd : d = B.coefficients := ident.2.1.mp hspec
  have hUnit : B.UnitTraceIdentity M := ident.2.2.1.mpr hspec
  have hTrace : B.TraceIdentity M := ident.2.2.2.1.mpr hUnit
  have hDist : S.trace d = B.distribution := by
    rw [hd]
    exact (L.trace.decompose B N hB).2.1
  -- Transfer compatibility and one level for all active data.
  obtain ⟨hTrans, hCov⟩ := L.coverage L.chart L.levels L.unit L.whittaker L.product
    L.normalization L.transfer (levi C M r₀) P N d I ε hε hOC C hB hCof
  -- The common test chart and the evaluation on each Hecke test.
  obtain ⟨-, e, he, hev⟩ := L.chart L.levels L.unit X T K C
  have hEval : ∀ f, HeckeHypothesis.Evaluation B M N d I f (e f) := fun f =>
    HeckeHypothesis.evaluation_of_radius B M L N d I f (e f) (he f) hM hB hTrace
      (HeckeHypothesis.radius_on_display M L C r₀ N d I hinv hM hLev f (e f) (he f) (hev f))
  -- Twisted stabilization on the Hecke space.
  obtain ⟨hWeight, hIdentity, hStab⟩ := L.twisted L.centre L.trace L.fixed L.pairs
    L.component L.proper L.dictionary L.ordinary (levi C M r₀) P N d I R hIn hAdm hExp hM.1
    hB hSize (fun V _ h => hspec V h) hCov
  exact ⟨origin.1, hd, hDist, hTrace, hTrans, ⟨e, hEval⟩, hWeight, hIdentity, hStab⟩

end Langlands.Stabilization.Global
