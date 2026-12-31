import Langlands.Endoscopy.GlobalPacket.Exhaustion.ParameterTrace

/-! # Detecting a single selected fibre by finite probes of a family -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8200
set_option maxHeartbeats 13500000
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
open HeckeParameterSlice

/-- A probe compares the original twisted coefficient trace with the
independent level correction on matching families. Only blocks detecting
the specified site must have such probes. -/
def SiteProbes {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} (U : P.ComparisonData N d)
    {E : Type} [Field E] [NumberField E] [Algebra F E] {C : CuspidalData.{k}} {n : ℕ}
    {Φ : HeckeParameter X E C n} {O : AutomorphicModel X.D}
    (Y : P.SpectralExpansion Φ N d O) {Z : P.SimpleSites} {R : HeckeRanks F E C}
    (Q : Z.Spectra Φ R) (A₀ : U.Comparison) (ψ : LinearParameters C n) (j : Z.simple) : Prop :=
  let J := Z.family Φ U.ordinary Y.W'
  let t := Φ.t ψ
  let c := Φ.c ψ
  ∃ M : J.Models t c, ∀ l : J.fibre t c j,
    ∃ H : (J.expansion t c M).OrbitBlock, ⟨j, l⟩ ∈ H.indices ∧
    ∀ i ∈ H.indices, let p := H.probe i
      ∃ f : Fin p.size → X.D.space,
        (∀ b, J.system.Matches (f b) (p.test b).val) ∧
        ∀ᶠ L : Finset (FinitePlace F) in atTop, ∀ z : Fin p.size → ℂ,
          (∀ b, LevelCorrections.Value U Y Q (p.test b) L ψ (z b)) →
          ∑ b, p.coeff b * (S.trace (coeff Φ S d ψ) (A₀.e (f b)) - z b) = 0

/-- The probes suffice to exclude a specified simple site at a parameter,
without assuming global vanishing for that parameter or any packet formula. -/
def SiteProbesStatement : Prop :=
  LevelCorrectionsStatement.{r,u,v,w,k} →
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
    (Q : Z.Spectra Φ R) (A₀ : U.Comparison), U.AtParameters A₀ Y →
    let J := Z.family Φ U.ordinary Y.W'
    J.Frames → ∀ (ψ : LinearParameters C n) (j : Z.simple), SiteProbes U Y Q A₀ ψ j →
      (J.stage j).selected ψ = ∅ ∧
      J.traceForm ψ (Y.traceable Q U.ordinary (Φ.t ψ) (Φ.c ψ)) j = 0 ∧
      (J.stage j).inside ψ = ⊥

end Langlands.Endoscopy.GlobalPacket.Exhaustion
