import Langlands.Endoscopy.GlobalPacket.Exhaustion.SiteProbes
import Langlands.Endoscopy.GlobalPacket.Exhaustion.AbsentComponents

/-! # Stable support at simple sites from level identities and probes -/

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
universe r u v w k v' p' r' g' d' w' b d

/-- Transfer on the absent range for packets with empty ambient copy type,
component group annihilated by two and the given active weights. Local
occurrences may remain. -/
def AbsentTransfers {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient E)] {n : ℕ} {c : E ≃+* E}
    {T' : Target F n E c} {C : CuspidalData.{k}} (src : Source T' C)
    (G : HeckeSimple F E C n)
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {κ : Type} (H : HeckeLevi G.X A κ)
    [Fintype κ] [regular : ∀ l, Fintype (RegularClass (H.family.levi l))]
    {J : Type} (B : HeckeSystem G.X J) (rows : LinearParameters C n → B.Classes) : Prop :=
  ∀ ψ, src.Absent ψ → ∀ M : LocalPacket.{v',p',r',g',d',w'} G.X,
    IsEmpty M.C → (∀ x : M.Γ, x + x = 0) →
    (∀ V, G.X.V ⊆ V → M.S₀ ⊆ V →
      ∃ (O : ↥(B.active V) → Type b) (_ : ∀ e, Group (O e))
        (_ : ∀ e, Finite (O e)) (order : ↥(B.active V) → ℕ),
        ∀ e : B.active V, B.iota e.val = (order e : ℂ)⁻¹ * (Nat.card (O e) : ℂ)⁻¹) →
    M.Transfers.{v',p',r',g',d',w',b,d} G.D G.T.transfer.val (G.P.t ψ) (G.P.c ψ)
      H B (rows ψ) G.σ

/-- Use the comparison on the same expansion for the simple discrete trace,
proper inducing terms and proper endoscopic products. At an absent parameter
this gives stable vanishing and transfer for packets with no ambient copies. -/
def SiteSupportStatement : Prop :=
  SiteProbesStatement.{r,u,v,w,k} → LevelCorrectionsStatement.{r,u,v,w,k} →
  AbsentComponentsStatement.{k,v',p',r',g',d',w',b,d} → StableFactorsStatement.{k} →
  ProductRangeStatement.{k} → BlockCancellationStatement →
  LowerInductionStatement.{k} → ResidualSupportStatement.{k} →
  ∀ {F : Type} [Field F] [NumberField F] {Idx : Type u} {A : Diagram.{r,u} F Idx}
    {D : HeckeDiagram A} {X : HeckeStage F}
    [IsAffineHom X.G.X.hom] [LocallyOfFiniteType X.G.X.hom]
    {K : AdelicLevels F X.G} {ram : Finset (FinitePlace F)} {I : Type w}
    {T : AdelicTwist F X.G} {S : AdelicSpectrum.{v,w} T K ram I}
    {B : AdelicEndoscopicFamily.{v,w,v,w,0} S} {P : D.Twisted B}
    {N : AdelicSpectralNorms T} {d : I → ℂ} (U : P.ComparisonData N d)
    {E : Type} [Field E] [NumberField E] [Algebra F E] [CompactSpace (AdeleQuotient E)] {C : CuspidalData.{k}} {n : ℕ}
    {Φ : HeckeParameter X E C n} {O : AutomorphicModel X.D}
    (Y : P.SpectralExpansion Φ N d O) {Z : P.SimpleSites} {R : HeckeRanks F E C}
    (Q : Z.Spectra Φ R) (A₀ : U.Comparison), U.AtParameters A₀ Y →
    let J := Z.family Φ U.ordinary Y.W'
    R.Below n → J.Frames → ∀ (j : Z.simple) {c : E ≃+* E} {T' : Target F n E c}
      (src : Source T' C),
      letI := Z.affine j.val
      letI := Z.finiteType j.val
      let G := (Q.family U.ordinary Y.W').stage j
      let a := Q.model j
      let B₀ := D.proper (P.site j.val)
      let W := fun ψ => (Q.proper U.ordinary Y.expansions (Φ.t ψ) (Φ.t_nonneg ψ) j).C'
      (∀ ψ, src.Absent ψ → SiteProbes U Y Q A₀ ψ j) →
      (∀ L (h : G.X.V ⊆ L), LowerInducing src G R a.H (_regular := a.M.classes) (G.D.level L h)) →
      (∀ ψ, src.Absent ψ → ∀ e, StableFactors src Φ R (Φ.t ψ) (Y := B₀.Y e)
        ((Q.products j (Φ.t ψ) (Φ.t_nonneg ψ)).σ e)
        (G.T.transfer.val ∘ (B₀.M e).T.transfer.val) (W ψ e)) →
      StableSupport src G ∧ ∀ L : PrincipalMatching G.X,
        AbsentTransfers.{k,v',p',r',g',d',w',b,d} src G a.H (regular := a.M.classes)
          (L.system B₀) (fun ψ => L.rows B₀ (G.stable (Φ.t ψ)) (W ψ))

end Langlands.Endoscopy.GlobalPacket.Exhaustion
