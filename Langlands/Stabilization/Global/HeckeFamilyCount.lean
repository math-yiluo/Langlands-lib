import Langlands.Stabilization.Global.HeckeSpectralWindow
import Langlands.Stabilization.Global.HeckeTraceClass
import Langlands.Stabilization.Global.HeckePreliminary

/-! # Counted spectra on a family of simple endoscopic groups -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL Langlands.Endoscopy.Data
open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Global.HeckeSystem.SimpleFamily

universe u i w

variable {F : Type} [Field F] [NumberField F]
  {K : Type} [Field K] [NumberField K] [Algebra F K]
  {A : CuspidalData.{u}} {N : ℕ} {Z : HeckeStage F} {E : Type i}
  {W : Type w} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {B : HeckeSystem Z E} {P : HeckeParameter Z K A N} {C' : ℝ → B.Classes}
  (J : B.SimpleFamily P C' L a)

/-- A resolution at all finite levels for the canonical right action of each
simple datum. The dimensions and differential operators can vary with the datum. -/
structure Resolutions where
  dim : J.simple → ℕ
  smooth : ∀ e, SmoothOfRelativeDimension (dim e) (J.stage e).X.G.X.hom
  spectrum : ∀ e, CountedDiscreteSpectrum (smooth e)
    (canonicalL2RightAction F (J.stage e).X.G centralSplitTorusCharacter.{0}
      (J.stage e).D.reductive)

namespace Resolutions

variable {J} (R : J.Resolutions) (t : ℝ) (c : Z.U.CA Z.D)

include R in
theorem traceable : J.Traceable t c :=
  fun e f => (J.stage e).D.operator_traceClass (R.spectrum e) (B.M e.val).T.transfer.val t c f

include R in
theorem finiteMultiplicity : J.FiniteMultiplicity t c :=
  fun e b => (J.stage e).D.finiteDimensional_multSpace (R.spectrum e) b.val

/-- Uniformity is only required for a single Hecke bound on a single group. -/
def SpectralBounds : Prop :=
  ∀ e : J.simple, ∀ b : (B.Y e.val).D.Bound,
    (J.stage e).D.HasSpectralBound (R.spectrum e) (J.fibre t c e) b

theorem bounded (h : R.SpectralBounds t c) : J.Bounded t c := by
  intro e b
  obtain ⟨U, hU⟩ := (J.stage e).D.exists_character_support (R.spectrum e) (h e b)
  exact ⟨U, fun f hf => hU ⟨f.val, f.property.1⟩ hf⟩

theorem characterInputs
    (hs : ∀ t, 0 ≤ t → ∀ c, ¬ P.Occurs t c → R.SpectralBounds t c)
    (hi : ∀ t, 0 ≤ t → ∀ c, ¬ P.Occurs t c →
      ∀ M : J.Models t c, (J.expansion t c M).Isolates) :
    J.CharacterInputs :=
  fun t ht c hc => ⟨R.finiteMultiplicity t c, R.bounded t c (hs t ht c hc), hi t ht c hc⟩

/-- Apply the weighted character implication directly to the vanishing sum
off the parameter image. Only one choice of isolating models is needed here. -/
theorem empty_of_offImage (hweights : HeckeWeightsStatement.{u,i,w})
    (hm : HeckeMultiplicityStatement.{0}) (hl : LeadingOrbitSumsStatement.{i,i,0,0,0})
    (hp : HeckePositiveStatement.{w,i,0,i,0})
    (hs : R.SpectralBounds t c) (ho : J.OffImage t c)
    (M : J.Models t c) (hi : (J.expansion t c M).Isolates) :
    ∀ e : J.simple, J.fibre t c e = ∅ ∧
      ∀ f, operatorTrace ((J.stage e).D.operator (B.M e.val).T.transfer.val t c f) = 0 := by
  have H := (hweights hm hl hp J t c (R.traceable t c)).2 M
  exact H.2.2.2 (R.bounded t c hs) (R.finiteMultiplicity t c) hi
    (fun Y => (ho.vanishing Y).tsum_eq)

end Resolutions

end Langlands.Stabilization.Global.HeckeSystem.SimpleFamily
