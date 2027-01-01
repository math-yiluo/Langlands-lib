import Langlands.Endoscopy.GlobalPacket.Exhaustion.OmittedSites
import Langlands.Stabilization.Global.HeckeFromMWParameters
import Langlands.Stabilization.StandardModel.LevelComparison

/-! # Omitting simple sites by comparison on a twisted fibre -/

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
open HeckeOrigin StandardModel Langlands.Endoscopy.Generic Coefficient
universe r u v w k a₁ a₂ a₃ s

/-- The two regroupings for a parameter with more than one block. The
regular terms use the actual nonzero pairs. The elliptic terms are indexed
on the full support but the omitted simple coordinates have value zero. -/
def RetainedExpansion {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} (U : P.ComparisonData N d)
    {E : Type} [Field E] [NumberField E] [Algebra F E] {C : CuspidalData.{k}} {n : ℕ}
    {Φ : HeckeParameter X E C n} {O : AutomorphicModel X.D}
    (Y : P.SpectralExpansion Φ N d O) (Z : P.SimpleSites)
    (φ : LinearParameters C n) (omitSet : Set B.J) : Prop :=
  let J := Z.family Φ U.ordinary Y.W'
  let H := levi U.chart U.model U.reference
  B.L.twist ^ 2 ∈ B.L.dual ∧
  ∃ (h : SigmaStatement) (R : Type s) (_ : Group R) (ψ : ParameterImage B.L.toMatrixLGroup R)
    (T₀ : TwistedBarred B.L ψ) (V : LevelComparison.TwistedValues X T₀),
    (ψ.twisted B.L.twist).Nonempty ∧ Reductive ψ.centralizer ∧ neutral ψ.centralizer = ψ.centralizer ∧
    let sign := fun _ : Unit => ((V.sign : ℤ) : ℂ)
    (∀ f : X.D.space, ∀ᶠ W : Finset (FinitePlace F) in atTop,
      ∀ (l : X.Level W) (a : Display (X := X) S d W), includeLevel l = f →
      (∀ p ∈ a.pairs, S.part d W p.1 p.2 ≠ 0) →
      let δ := joint U.chart N a
      H.DiscreteBlocks Φ δ ∧
      Nonempty (LevelComparison.RegularAt.{a₁,a₂,0,0} H δ
        (δ.fibre (id ∘ classOf) (Φ.t φ) (Φ.c φ)) l (I := Unit) (S := fun _ => T₀.fibre)
        (fun _ => V.weyl) 1 2 sign (fun _ => V.op f))) ∧
    ∀ (f : X.D.space) (g : J.system.Fam), J.system.Matches f g.val →
      Nonempty (LevelComparison.EllipticAt.{a₁,a₂,a₃,0} (P.system.support J.datum J.ell J.σ g)
        P.system.iota (fun e => if e ∈ omitSet then 0 else TwistedBalance.stable J φ e (J.system.member e g))
        T₀.group (fun _ : Unit => V.reps) h.constants 1 2
        (T₀.proj (twistedInclusion B.L ψ ψ.distinguished)).val 1 sign (fun _ => V.endo f))

/-- At a nonsingleton parameter the regular and elliptic expansions imply
an identity on the stable forms of the remaining sites. -/
def TwistedOmissionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} (U : P.ComparisonData N d)
    {E : Type} [Field E] [NumberField E] [Algebra F E] {C : CuspidalData.{k}} {n : ℕ}
    {Φ : HeckeParameter X E C n} {O : AutomorphicModel X.D}
    (Y : P.SpectralExpansion Φ N d O) (Z : P.SimpleSites)
    (A₀ : U.Comparison) (φ : LinearParameters C n) (omitSet : Set B.J), U.AtParameters A₀ Y →
    φ.val.val.card ≠ 1 → omitSet ⊆ Z.simple →
    RetainedExpansion.{r,u,v,w,k,a₁,a₂,a₃,s} U Y Z φ omitSet →
    RemainingForms (Z.family Φ U.ordinary Y.W') φ omitSet (Y.W (Φ.t φ))

end Langlands.Endoscopy.GlobalPacket.Exhaustion
