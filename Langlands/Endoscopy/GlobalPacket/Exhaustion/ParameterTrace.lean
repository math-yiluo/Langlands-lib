import Langlands.Endoscopy.GlobalPacket.Exhaustion.FamilyTrace
import Langlands.Endoscopy.GlobalPacket.Exhaustion.LevelCorrections
import Langlands.Stabilization.Global.HeckeParameterSlice

/-! # Spectral coefficients, level corrections and the selected packet traces -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 7500000
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL Langlands.Endoscopy.Data
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.Stabilization.Spectral Langlands.Stabilization.Spectral.AdelicTwist.Stability

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Langlands.Stabilization.Spectral.Theorem
open Langlands.Stabilization
universe r u v w k

open HeckeParameterSlice HeckeRegroup
universe v' p' r' g' d' w'

/-- The original coefficient vector restricted to a parameter is compared
both to the full joint shell and to one series over all simple packet copies. -/
def ParameterTrace {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} (U : P.ComparisonData N d)
    {E : Type} [Field E] [NumberField E] [Algebra F E] {C : CuspidalData.{k}} {n : ℕ}
    {Φ : HeckeParameter X E C n} {O : AutomorphicModel X.D}
    (Y : P.SpectralExpansion Φ N d O) {Z : P.SimpleSites} {R : HeckeRanks F E C}
    (Q : Z.Spectra Φ R)
    (A₀ : U.Comparison)
    (M : ∀ j : Z.simple, LinearParameters C n →
      OccurrenceModel.{v',p',r',g',d',w'} ((Z.family Φ U.ordinary Y.W').stage j).X (Z.σ j.val)) : Prop :=
  let J := Z.family Φ U.ordinary Y.W'
  Result Y ∧ ∀ f : X.D.space,
    (∃ V : J.system.Fam, J.system.Matches f V.val) ∧
    ∀ V : J.system.Fam, J.system.Matches f V.val →
    ∀ᶠ L : Finset (FinitePlace F) in atTop,
      X.V ⊆ L ∧ (∃ l : X.Level L, includeLevel l = f) ∧
      ∀ ψ : LinearParameters C n,
        let dψ := coeff Φ S d ψ
        let tr := S.trace dψ (A₀.e f)
        HasSum (fun a : Shell N (Φ.t ψ) × K.Character L =>
          S.trace (S.part dψ L a.1.val a.2) (A₀.e f)) tr ∧
        (∃! z, LevelCorrections.Value U Y Q V L ψ z) ∧
        ∀ z, LevelCorrections.Value U Y Q V L ψ z ↔ HasSum (FamilyTrace.term J M ψ V) (tr - z)

/-- The comparison is independent of choices of proper matches. A single
level threshold for each test and matching family covers all parameters. -/
def ParameterTraceStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} (U : P.ComparisonData N d)
    {E : Type} [Field E] [NumberField E] [Algebra F E] {C : CuspidalData.{k}} {n : ℕ}
    {Φ : HeckeParameter X E C n} {O : AutomorphicModel X.D}
    (Y : P.SpectralExpansion Φ N d O) {Z : P.SimpleSites} {R : HeckeRanks F E C}
    (Q : Z.Spectra Φ R)
    (A₀ : U.Comparison)
    (M : ∀ j : Z.simple, LinearParameters C n →
      OccurrenceModel.{v',p',r',g',d',w'} ((Z.family Φ U.ordinary Y.W').stage j).X (Z.σ j.val)),
    U.AtParameters A₀ Y → (∀ j, Assembled ((Z.family Φ U.ordinary Y.W').stage j) (M j)) →
    ParameterTrace U Y Q A₀ M

end Langlands.Endoscopy.GlobalPacket.Exhaustion
