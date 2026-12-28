import Langlands.Endoscopy.Tempered.CriticalMWStatement
import Langlands.Endoscopy.Tempered.CriticalProperStatement
import Langlands.Stabilization.Global.HeckeAdaptedFrame
import Langlands.Stabilization.Global.SimpleGlobal
import Langlands.Stabilization.Global.HeckeIdentityTest
import Langlands.Stabilization.StandardModel.CriticalCoefficients

/-! # Simultaneous comparisons at the critical parameter -/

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
open Generic Langlands.Stabilization Langlands.Stabilization.StandardModel
open Langlands.Stabilization.Global HeckeSpectrum Spectral
open Coefficient FibreComparison TwistedBalance
open LevelComparison

universe u v w i g r o a I B O x S U c G V f h s b W Y k R d m n
universe V₁ p₁ p₂ p₃ r₁ u₁ v₁ w₁
open Filter HeckeOrigin Langlands.Global.RestrictionSplitCentre
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction
open Langlands.Endoscopy.Global Langlands.Endoscopy.TransferFactor.Global
open Spectral.AdelicTwist.Stability
open Spectral.Theorem HeckeRealization
universe q₁ t₁ z₁
open StandardModel.ParameterImage EllipticFamilies HeckeDiagram CriticalBalance
open Langlands.CompactIwasawa
set_option maxRecDepth 6000
set_option maxHeartbeats 6000000
set_option synthInstance.maxHeartbeats 200000
universe b₁ z₂

namespace CriticalTrace

variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
  {C : CuspidalData.{B}} {n : ℕ} {X : HeckeStage F} {Φ : HeckeParameter X E C n}
  {Idx : Type} {H : HeckeSystem X Idx} {W₀ : Type} [Group W₀] [TopologicalSpace W₀]
  {L₀ : TwistedMatrixLGroup W₀} {a₀ : W₀ → ComplexGL L₀.n} {C' : ℝ → H.Classes}
  (J : H.SimpleFamily Φ C' L₀ a₀)

/-- Two tests on the simple sites, to be instantiated by the proper system
of the parameter expansion. -/
structure Criteria where
  other : J.simple → Prop
  regroup : ∀ (j : J.simple) {R₀ : Type V₁} [Group R₀]
    {ψ : ParameterImage (datumLGroup (J.datum j.val)) R₀} {p : FinitePlace F},
    ComponentForms ψ (H.Y j.val).D (J.σ j.val) p → Prop

/-- Local models used to lift a test at one site. -/
def Block (j : J.simple) : Prop :=
  ∃ D₀ : J.system.BlockRealization j.val (fun _ => .refl _),
    D₀.InfiniteModel ∧ ∀ p, D₀.FiniteModel.{0,0,b₁,z₂} p

/-- Conditions giving the half-weight on each relevant unitary member. -/
def Half (j : J.simple) : Prop :=
  (∃ Ac : Coefficient.GlobalData F (J.datum j.val), StandardModel.SimpleTwist Ac) ∧
    Subsingleton (J.datum j.val).Out

/-- Consequences of the comparisons for the same family, predictions and
choice of proper systems, with the local requirements still explicit. -/
structure Ready (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{0,V₁,0})
    (σ : SigmaStatement) (φ : LinearParameters C n)
    (M : ∀ j : J.simple, J.system.Test j.val →ₗ[ℂ] ℂ) (tests : Criteria.{B,V₁} J) : Prop where
  admissible : H.Admissible
  symmetric : H.SymmetricTransfer J.σ
  central : ∀ j, (H.Y j).D.X = ⊥
  bounds : ∃ res : J.Resolutions, res.SpectralBounds (Φ.t φ) (Φ.c φ)
  covers : ∀ j : J.simple, (J.stage j).D.Covers (H.M j.val).T.transfer.val (Φ.t φ) (Φ.c φ)
  lift : ∀ j, Block.{B,b₁,z₂} J j → J.system.Lifts j.val
  weight : ∀ j, Half J j → H.iota j.val = 1 / 2
  balance : Balanced J φ M
  away : ∀ S : Finset Idx, (∀ j : J.simple, j.val ∉ S → tests.other j) → Away J φ M S
  ordinary : ∀ (j : J.simple) (Ac : Coefficient.GlobalData F (J.datum j.val))
    {R₀ : Type V₁} [Group R₀] {ψ : ParameterImage (datumLGroup (J.datum j.val)) R₀}
    {p : FinitePlace F} (L : ComponentForms ψ (H.Y j.val).D (J.σ j.val) p),
    StandardModel.SimpleTwist Ac → L.Identities hs ha → tests.regroup j L →
      ClassicalComparison J φ M hs ha σ j Ac L

/-- At a selected site use the regular and elliptic regroupings and fibre
descent. Elsewhere test the proper sum directly against the remainder. -/
def atExpansion
    {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
    {C : CuspidalData.{B}} {n : ℕ} {X : HeckeStage F} {Φ : HeckeParameter X E C n}
    {Idx : Type u₁} {A : Diagram.{r₁,u₁} F Idx} {D : HeckeDiagram A}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w₁}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v₁,w₁} T K ram I}
    {B : AdelicEndoscopicFamily.{v₁,w₁,v₁,w₁,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} {O : AutomorphicModel X.D}
    (Y : P.SpectralExpansion Φ N d O) {Z : P.SimpleSites} {R : HeckeRanks F E C}
    (Q : Z.Spectra Φ R) (h : D.Inputs) (φ : LinearParameters C n)
    (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{0,V₁,0}) (σ : SigmaStatement)
    (M : ∀ j : Z.simple, (Z.family Φ h Y.W').system.Test j.val →ₗ[ℂ] ℂ) :
    Criteria.{B,V₁} (Z.family Φ h Y.W') :=
    let J := Z.family Φ h Y.W'
    let t := Φ.t φ
    let c := Φ.c φ
    let ht := Φ.t_nonneg φ
    { other := fun j =>
        let G := J.stage j
        let q := G.T.transfer.val
        let U := Z.properSystem Φ R h j t ht (Q.products j t ht) Y.expansions
        let _ := Z.affine j.val
        let _ := Z.finiteType j.val
        let a := Q.model j
        let value := fun (g : U.B.Tests) e =>
          (U.B.Y e).component (q ∘ (U.B.M e).T.transfer.val) (U.C' e) c (g e)
        ∀ f : J.system.Test j.val,
          ∃ (V : Finset (FinitePlace F)) (hv : G.X.V ⊆ V) (fV : G.X.Level V) (g : U.B.Tests),
            includeLevel fV = ⟨f.val, f.property.1⟩ ∧ U.B.Matching V fV g ∧
            let δ := a.discrete.level V hv
            a.H.remainder δ (δ.fibre (q ∘ classOf) t c) fV =
              (∑ e ∈ U.B.active V, U.B.iota e * value g e) + M j f
      regroup := fun j {_} [_] {ψ} {_} L =>
        let G := J.stage j
        let q := G.T.transfer.val
        let U := Z.properSystem Φ R h j t ht (Q.products j t ht) Y.expansions
        let _ := Z.affine j.val
        let _ := Z.finiteType j.val
        let a := Q.model j
        let value := fun (g : U.B.Tests) e =>
          (U.B.Y e).component (q ∘ (U.B.M e).T.transfer.val) (U.C' e) c (g e)
        ∃ W : Fibres L, Descends L hs W ∧
          let H₀ := outerStabilizer (J.datum j.val) ψ
          let S₀ := (L.terms hs ha).S
          let sign := fun x : S₀ => (((L.terms hs ha).sign x : ℤ) : ℂ)
          (∀ f : J.system.Test j.val, ∃ᶠ V : Finset (FinitePlace F) in atTop,
            ∀ (hv : G.X.V ⊆ V) (fV : G.X.Level V), includeLevel fV = ⟨f.val, f.property.1⟩ →
            let δ := a.discrete.level V hv
            Nonempty (RegularAt.{p₁,p₂,0,0} a.H δ (δ.fibre (q ∘ classOf) t c) fV (I := S₀)
              W.weyl H₀.index 1 sign (fun x y => W.op x y f)) ∧
            ∀ g : ∀ e, (U.B.Y e).Level V,
              (∀ e, (U.B.M e).Matches (includeLevel fV) (includeLevel (g e))) →
              let val := value (fun e => includeLevel (g e))
              Nonempty (EllipticAt.{p₁,p₂,p₃,0} (insert none ((U.B.active V).image some))
                (fun e => e.elim 1 U.B.iota) (fun e => e.elim (M j f) val) (I := S₀)
                L.barred.group W.reps σ.constants H₀.index 1 (L.barred.proj ψ.distinguished).val
                ψ.s sign (fun x y => W.endo x y f))) }

/-- The single twisted display calculation uses the parameter image of the
chosen row, and the same predictions as the ordinary tests. -/
def atTwist
    {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E] [Algebra F E]
    {C : CuspidalData.{B}} {n : ℕ} {X : HeckeStage F} {Φ : HeckeParameter X E C n}
    {Idx : Type u₁} {A : Diagram.{r₁,u₁} F Idx} {D : HeckeDiagram A}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w₁}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v₁,w₁} T K ram I}
    {B₀ : AdelicEndoscopicFamily.{v₁,w₁,v₁,w₁,0} S} {P : D.Twisted B₀}
    {N : AdelicSpectralNorms T} {d : I → ℂ} {O : AutomorphicModel X.D}
    (U : P.ComparisonData N d) (Y₀ : P.SpectralExpansion Φ N d O) (sites : P.SimpleSites)
    (h : SigmaStatement) (φ : LinearParameters C n)
    (e : sites.simple) {R₀ : Type V₁} [Group R₀] (ξ : R₀ →* (sites.datum e.val).group)
    (M₀ : ∀ j : sites.simple, (sites.family Φ U.ordinary Y₀.W').system.Test j.val →ₗ[ℂ] ℂ) : Prop :=
    let H := P.system
    let J := sites.family Φ U.ordinary Y₀.W'
    let t := Φ.t φ
    let c := Φ.c φ
    let L := levi U.chart U.model U.reference
    let ψ := CriticalRow.ambientImage (J.datum e.val) ξ
    (∀ u, B₀.a (ξ u).val.2 = 1) ∧ B₀.L.twist ^ 2 ∈ B₀.L.dual ∧
    Reductive ψ.centralizer ∧ neutral ψ.centralizer = ψ.centralizer ∧
    ∃ (T : TwistedBarred B₀.L ψ) (Y : TwistedValues X T),
        let sign := fun _ : Unit => ((Y.sign : ℤ) : ℂ)
        (∀ f : X.D.space, ∃ᶠ V : Finset (FinitePlace F) in atTop,
          IsUnitOff K.L V (Y₀.e f).val →
          ∀ (fV : X.Level V) (a : Display (X := X) S d V), includeLevel fV = f →
          (∀ p ∈ a.pairs, S.part d V p.1 p.2 ≠ 0) →
          let δ := joint U.chart N a
          L.DiscreteBlocks Φ δ ∧
          Nonempty (RegularAt.{p₁,p₂,0,0} L δ (δ.fibre (id ∘ classOf) t c) fV (I := Unit)
            (S := fun _ => T.fibre) (fun _ => Y.weyl) 1 2 sign (fun _ => Y.op f))) ∧
        (∀ (f : X.D.space) (F : J.system.Fam), J.system.Matches f F.val →
          Nonempty (EllipticAt.{p₁,p₂,p₃,0} (H.support J.datum J.ell J.σ F) H.iota
            (fun j => predicted J φ M₀ j (J.system.member j F)) T.group (fun _ : Unit => Y.reps)
            h.constants 1 2 (T.proj (twistedInclusion B₀.L ψ ψ.distinguished)).val 1 sign
            (fun _ => Y.endo f)))

end CriticalTrace

open CriticalTrace

/-- Produce simultaneous comparisons on the actual sites of the expansion,
with the ordinary regroupings required only at the selected parameters. -/
def CriticalTraceStatement : Prop :=
  SpectralStabilizationStatement.{v₁,w₁,v₁,w₁,0,q₁,t₁,z₁} →
  Descent.TripletDescentStatement.{0,0,0,0,0} →
  HeckeConstituentStatement.{v₁,w₁} → HeckeRealizationStatement.{v₁,w₁} →
  HeckeRealization.Laws.{v₁,w₁} →
  HeckeIdentityTestStatement →
  ∀ (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{0,V₁,0})
    (h : SigmaStatement) {P : TablePlace.{u,v,w,i,g,r,o,a}}
    (E : CriticalRow.{u,v,w,i,g,r,o,a,I,0,B,O,x,S,U,c,G,V,f,h,s,b,W,Y,k,R,d,m,n} P)
    (assembled : E.simple.Assembled) (deg : P.CriticalDegree E.setting E.simple)
    {Z : HeckeStage E.setting.K} [IsAffineHom Z.G.X.hom] [LocallyOfFiniteType Z.G.X.hom]
    (D : HeckeParameter Z E.setting.E E.setting.C E.setting.N)
    {K : AdelicLevels E.setting.K Z.G} {ram : Finset (FinitePlace E.setting.K)} {Idx : Type w₁}
    {θ : AdelicTwist E.setting.K Z.G} {S : AdelicSpectrum.{v₁,w₁} θ K ram Idx}
    {Idx₀ : Type u₁} {Δ : Diagram.{r₁,u₁} E.setting.K Idx₀} {O : HeckeDiagram Δ}
    {B₀ : AdelicEndoscopicFamily.{v₁,w₁,v₁,w₁,0} S} (P₀ : O.Twisted B₀)
    {N : AdelicSpectralNorms θ} {d : Idx → ℂ} (U : P₀.ComparisonData N d)
    (W : Formula.{v₁,w₁,v₁,w₁,0,q₁} B₀ d), W.Induction →
    Formula.Separation.{v₁,w₁,v₁,w₁,0,q₁,t₁,z₁} W N →
    ∀ (O₀ : AutomorphicModel Z.D),
    HeckeDiagram.Twisted.ComparisonData.ParameterData D S N d O₀ →
    let H := P₀.system
    let φ := E.linear assembled deg
    ∃ (A₀ : U.Comparison) (Y₀ : P₀.SpectralExpansion D N d O₀), U.AtParameters A₀ Y₀ ∧
    ∀ (sites : P₀.SimpleSites),
    let J := sites.family D U.ordinary Y₀.W'
    ∀ {R₁ : HeckeRanks E.setting.K E.setting.E E.setting.C} (Q : sites.Spectra D R₁),
    letI := sites.affine
    letI := sites.finiteType
    (∀ j, j ∉ sites.simple → (H.Y j).D.X = ⊥) →
    ∀ hK : ∀ b, IsMaximalCompact (J.stage b).X.D.K,
    (∀ b, CanonicalHalfMass (J.stage b).D.reductive (J.stage b).D.atInfinity.1.smooth
      ((J.stage b).D.traceFrame (hK b)).Z) →
    ∀ (e : J.simple) {R₀ : Type V₁} [Group R₀] (ξ : R₀ →* (J.datum e.val).group)
      (M₀ : ∀ j : J.simple, J.system.Test j.val →ₗ[ℂ] ℂ),
      atTwist.{B,V₁,p₁,p₂,p₃,r₁,u₁,v₁,w₁} U Y₀ sites h φ e ξ M₀ →
        Ready.{B,V₁,b₁,z₂} J hs ha h φ M₀
          (atExpansion.{B,V₁,p₁,p₂,p₃,r₁,u₁,v₁,w₁} Y₀ Q U.ordinary φ hs ha h M₀)

end Langlands.Endoscopy.Tempered
