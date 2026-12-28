import Langlands.Stabilization.Global.HeckeFromMWParameters
import Langlands.Stabilization.Global.HeckeAdaptedFrame
import Langlands.Stabilization.Global.SimpleGlobal
import Langlands.Stabilization.Global.HeckeIdentityTest
import Langlands.Stabilization.StandardModel.CriticalCoefficients

/-! # Simple sites of the restricted comparison -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.Global.AdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Endoscopy.Data

namespace Langlands.Endoscopy.Tempered
open Langlands.Stabilization Langlands.Stabilization.StandardModel
open Langlands.Stabilization.Global HeckeSpectrum Spectral Coefficient
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Endoscopy.Global
open Spectral.AdelicTwist.Stability HeckeDiagram
open Langlands.CompactIwasawa

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000
universe r u v w z b z₁

/-- Common bounds, lifts and coefficient identifications on the very simple
family used for parameter comparison. -/
def CriticalSitesStatement : Prop :=
  HeckeIdentityTestStatement →
  ∀ {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
    {C : CuspidalData.{z}} {n : ℕ} {X : HeckeStage F} {Φ : HeckeParameter X E C n}
    {Idx : Type u} {A : Diagram.{r,u} F Idx} {D : HeckeDiagram A}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} {O : AutomorphicModel X.D}
    (U : P.ComparisonData N d) (Y : P.SpectralExpansion Φ N d O)
    {Z : P.SimpleSites} {R : HeckeRanks F E C} (_Q : Z.Spectra Φ R),
    let J := Z.family Φ U.ordinary Y.W'
    letI := Z.affine
    letI := Z.finiteType
    (∀ j, j ∉ Z.simple → (P.system.Y j).D.X = ⊥) →
    ∀ hK : ∀ e, IsMaximalCompact (J.stage e).X.D.K,
    (∀ e, CanonicalHalfMass (J.stage e).D.reductive (J.stage e).D.atInfinity.1.smooth
      ((J.stage e).D.traceFrame (hK e)).Z) →
    P.system.Admissible ∧ P.system.SymmetricTransfer J.σ ∧
    (∀ j, (P.system.Y j).D.X = ⊥) ∧
    (∃ res : J.Resolutions, ∀ t c, res.SpectralBounds t c) ∧
    (∀ (e : J.simple) t c, (J.stage e).D.Covers (P.system.M e.val).T.transfer.val t c) ∧
    (∀ (e : J.simple) (D₀ : J.system.BlockRealization e.val (fun _ => .refl _)),
      D₀.InfiniteModel → (∀ p, D₀.FiniteModel.{0,0,b,z₁} p) →
      J.system.Lifts e.val ∧ Function.Surjective (J.system.member e.val)) ∧
    ∀ (e : J.simple) (Ac : GlobalData F (J.datum e.val)), SimpleTwist Ac →
      P.system.iota e.val = (arthurCoefficient Ac : ℂ) ∧
      (Subsingleton (J.datum e.val).Out → P.system.iota e.val = 1 / 2)

end Langlands.Endoscopy.Tempered
