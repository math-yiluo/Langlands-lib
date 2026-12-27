import Langlands.Stabilization.Global.HeckeFromMW
import Langlands.Stabilization.Global.HeckeParameterForms

/-! # Comparison at a parameter from MW spectral stabilization -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 4800000
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.RestrictionSplitCentre
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL Langlands.Endoscopy.Data
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction

namespace Langlands.Stabilization.Global
open HeckeSpectrum Spectral HeckeRegroup HeckeOrigin HeckeRealization
open Spectral.AdelicTwist.Stability Spectral.Theorem

universe r u v w q t z k

namespace HeckeDiagram.Twisted.ComparisonData
variable {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
  {D : HeckeDiagram A} {X : HeckeStage F}
  [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
  {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
  {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
  {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
  {N : AdelicSpectralNorms T} {d : I → ℂ} (U : P.ComparisonData N d)
  {E : Type} [Field E] [NumberField E] [Algebra F E] {C : CuspidalData.{k}} {n : ℕ}
  {Φ : HeckeParameter X E C n} {O : AutomorphicModel X.D}

/-- The general linear inputs in addition to the data for stabilization.
Only constituents with nonzero coefficient need a block sum and a realization. -/
structure ParameterData (Φ : HeckeParameter X E C n) (S : AdelicSpectrum.{v,w} T K ram I)
    (N : AdelicSpectralNorms T) (d : I → ℂ) (O : AutomorphicModel X.D) : Prop where
  blocks : HeckeSpectralImage.Isobaric Φ S d
  rigid : Φ.Rigid
  duality : Φ.Duality
  separates : Φ.Separates
  weights : HeckeSupported.Weights Φ N S d
  forms : ∀ i, d i ≠ 0 → HeckeConstituent.FromForms O (S.rep i)

/-- At every sufficiently large level one can use exactly the nonzero
pairs, simultaneously for every parameter and with the outside units. -/
def OnTests (Y : P.SpectralExpansion Φ N d O) : Prop :=
  let H := levi U.chart U.model U.reference
  ∀ f : X.D.space, ∀ᶠ V : Finset (FinitePlace F) in atTop,
    IsUnitOff K.L V (Y.e f).val ∧
    ∃ (fV : X.Level V) (a : Display (X := X) S d V),
      includeLevel fV = f ∧ (∀ p ∈ a.pairs, S.part d V p.1 p.2 ≠ 0) ∧
      ∀ ψ : LinearParameters C n,
        HeckeCanonical.OnDisplay Φ H P.system (joint U.chart N a) Y.W Y.W' ψ ∧
        (H.DiscreteBlocks Φ (joint U.chart N a) → ψ.val.val.card ≠ 1 →
          H.ProperOnly Φ (joint U.chart N a) P.system Y.W Y.W' ψ fV)

/-- The same level forms as the MW comparison, their expansion by global
classes, and the resulting identities for any chosen set of simple sites. -/
structure AtParameters (A₀ : U.Comparison) (Y : P.SpectralExpansion Φ N d O) : Prop where
  same : Y.e = A₀.e
  radius : Y.L = A₀.L
  levels : Y.U = A₀.R
  support : ∀ s, 0 ≤ s → HeckeSupported.Support Φ O (Y.U s) (Y.W s) s
  single : HeckeSpectralImage.LevelUnique Φ O → Φ.Single O Y.U Y.W
  display : ∀ V (a : Display (X := X) S d V) ψ,
    HeckeCanonical.OnDisplay Φ (levi U.chart U.model U.reference) P.system
      (joint U.chart N a) Y.W Y.W' ψ
  tests : U.OnTests Y
  simple : ∀ (Z : P.SimpleSites) (R : HeckeRanks F E C) (Q : Z.Spectra Φ R),
    let J := Z.family Φ U.ordinary Y.W'
    (∀ s, 0 ≤ s → P.system.FamilyIdentity J.datum J.ell J.σ id (Y.W s) (Y.W' s)) ∧
    (∀ ψ : LinearParameters C n, let ht := Y.traceable Q U.ordinary (Φ.t ψ) (Φ.c ψ)
      (∀ j : Z.simple, Y.AtParameter Q U.ordinary ψ j) ∧ J.Balance ψ ht Y.W) ∧
    (R.Below n → ∀ s, 0 ≤ s → ∀ c, ¬ Φ.Occurs s c → J.OffImage s c)

theorem at_parameters (hc : HeckeConstituentStatement.{v,w}) (hr : HeckeRealizationStatement.{v,w})
    (hl : HeckeRealization.Laws.{v,w}) (hp : B.SpectralIdentity d) (A₀ : U.Comparison)
    (h : ParameterData Φ S N d O) : ∃ Y : P.SpectralExpansion Φ N d O, U.AtParameters A₀ Y := by
  let H := levi U.chart U.model U.reference
  obtain ⟨W, R', W', he, hs, _, hall⟩ := @HeckeCanonical.specialize F _ _ X _ _ E _ _ _
    C n Φ U.model.A _ _ _ _ _ U.model.κ H _ U.model.classes _ P.system A₀.L A₀.R
    P.forms A₀.stabilization
  let Y : P.SpectralExpansion Φ N d O := {
    inputs := ⟨U.aligned, hp, h.blocks, h.rigid, h.duality, h.separates, h.weights⟩
    forms := h.forms
    chart := U.chart
    e := A₀.e
    same := fun f => (A₀.evaluation f).same
    L := A₀.L
    U := A₀.R
    W := W
    U' := R'
    W' := W'
    stabilization := A₀.stabilization
    expansions := he
    comparison := hs
    shell := fun V a s => (A₀.display V a s).2 }
  have hdisp := fun V (a : Display (X := X) S d V) ψ =>
    hall V (joint U.chart N a) ψ (A₀.display V a (Φ.t ψ)).1
  refine ⟨Y, rfl, rfl, rfl, Y.support hc, Y.single hc, hdisp, ?_, ?_⟩
  · intro f
    let L := HeckeCanonical.laws.{r,u,v,w}
    obtain ⟨_, e, ee, ev⟩ := L.chart L.levels L.unit X T K U.chart
    filter_upwards [ev f] with V hv
    let a := HeckeTransferred.display U.chart U.aligned hp V hv.1
    let fV : X.Level V := ⟨f.val, hv.2.1⟩
    refine ⟨?_, fV, a, rfl, fun _ ha => ha, fun ψ => ⟨hdisp V a ψ, ?_⟩⟩
    · rw [Y.same, ← ee f]
      exact hv.2.2
    · exact fun hd hn => (hdisp V a ψ).2 h.rigid.separatesBlocks hd hn fV
  · intro Z R Q J
    refine ⟨Y.identity Q U.ordinary, ?_, Y.off hc Q U.ordinary hr hl⟩
    intro ψ ht
    refine ⟨Y.at_parameter Q U.ordinary hr hl ψ, ?_⟩
    exact J.balance ψ ht Y.W (Y.identity Q U.ordinary _ (Φ.t_nonneg ψ))

end HeckeDiagram.Twisted.ComparisonData

/-- One MW comparison for all parameter data, with the same traces on
every display. Only the assertion off the image uses induction on degree. -/
def HeckeFromMWParametersStatement : Prop :=
  SpectralStabilizationStatement.{v,w,v,w,0,q,t,z} →
  Descent.TripletDescentStatement.{0,0,0,0,0} →
  HeckeConstituentStatement.{v,w} → HeckeRealizationStatement.{v,w} →
  HeckeRealization.Laws.{v,w} →
  ∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} (U : P.ComparisonData N d)
    (W : Formula.{v,w,v,w,0,q} B d), W.Induction →
    Formula.Separation.{v,w,v,w,0,q,t,z} W N →
    U.Conclusion ∧ ∀ (A₀ : U.Comparison)
      {E : Type} [Field E] [NumberField E] [Algebra F E] {C : CuspidalData.{k}} {n : ℕ}
      (Φ : HeckeParameter X E C n) (O : AutomorphicModel X.D),
      HeckeDiagram.Twisted.ComparisonData.ParameterData Φ S N d O →
      ∃ Y : P.SpectralExpansion Φ N d O, U.AtParameters A₀ Y

end Langlands.Stabilization.Global
