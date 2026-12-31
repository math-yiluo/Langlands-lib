import Langlands.Endoscopy.GlobalPacket.Exhaustion.CountedAssembly
import Langlands.Endoscopy.GlobalPacket.Exhaustion.ResidualSupport
import Langlands.Endoscopy.GlobalPacket.Exhaustion.AbsentTransfer
import Langlands.Endoscopy.GlobalPacket.Exhaustion.ProperTransfer

/-! # Counted comparison from arithmetic and transfer data -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 7000000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.HarmonicAnalysis
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Packet Parameter.GlobalGL
universe k v r w m n q b d a u₁ u₂ u₃ o

/-- Input on three arithmetic branches, before integrating the actions.
Absent parameters use the support of the individual stable rows. -/
structure RangeInputs {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient E)] {N : ℕ} {c : E ≃+* E}
    {T : Target F N E c} {C : CuspidalData.{k}} (S : Source T C)
    (G : HeckeSimple F E C N) (M : LinearParameters C N → LocalPacket.{v,w+1,r,0,0,w} G.X)
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {κ : Type} (H : HeckeLevi G.X A κ)
    [Fintype κ] [_regular : ∀ l, Fintype (RegularClass (H.family.levi l))]
    {J : Type} (Y : HeckeSystem G.X J) (rows : LinearParameters C N → Y.Classes) : Prop where
  presented : PresentedFamily.{k,v,r,w,m,n,q} S G M
  cover : HeckeData.Covers G.X.U.K
  involutions : LocalInvolutions G.X.D G.σ G.X.U.K
  compact : ∀ i, G.X.D.CompactAt i
  residual : ∀ L (h : G.X.V ⊆ L), ResidualInducing S G H (G.D.level L h)
  stable : ∀ ψ, S.Admissible ψ →
    ∀ measureData : AdelicHaarFactors F G.X.G (sliceUnits G.X) (slicePlaces (M ψ).S₀),
      (∀ i ∈ slicePlaces (M ψ).S₀, measureData.localMeasure i = (M ψ).measure i) →
      ∀ L, G.X.V ⊆ L → (M ψ).S₀ ⊆ L →
        (M ψ).StableAt.{v,w+1,r,0,0,w,b,d,a} G.T.transfer.val (G.P.c ψ) Y (rows ψ) G.σ measureData L
  proper : ∀ ψ, S.Proper ψ → ∀ L (h : G.X.V ⊆ L), (M ψ).S₀ ⊆ L →
    (M ψ).LiftedAt.{v,w+1,r,0,0,w,b,d,u₁,u₂,u₃,o} G.D G.T.transfer.val
      (G.P.t ψ) (G.P.c ψ) H Y (rows ψ) G.σ h
  absent : ∀ ψ, S.Absent ψ → (∀ x : (M ψ).Γ, x + x = 0) ∧
    ∀ L, G.X.V ⊆ L → (M ψ).S₀ ⊆ L →
    (∃ (O : ↥(Y.active L) → Type b) (_ : ∀ e, Group (O e)) (_ : ∀ e, Finite (O e))
      (order : ↥(Y.active L) → ℕ), ∀ e : Y.active L,
        Y.iota e.val = (order e : ℂ)⁻¹ * (Nat.card (O e) : ℂ)⁻¹) ∧
    ∀ l : G.X.Level L, l.val ∈ G.X.D.symmetric G.σ → ∀ e ∈ Y.active L,
      ∃ y, (Y.M e).Matches (includeLevel l) y ∧
        ∀ i ∈ (rows ψ e y).support, G.T.transfer.val ((Y.M e).T.transfer.val i) ≠ G.P.c ψ

/-- Obtain one family of actions for both the prescribed counts and
the comparison on the original discrete display. -/
def RangeTransferStatement : Prop :=
  CountedAssemblyStatement.{k,v,r,w,m,n,q,b,d} → DiscreteRangeStatement.{k} →
  ∀ {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient E)] {N : ℕ} {c : E ≃+* E}
    {T : Target F N E c} {C : CuspidalData.{k}} (S : Source T C)
    (G : HeckeSimple F E C N) (M : LinearParameters C N → LocalPacket.{v,w+1,r,0,0,w} G.X)
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {κ : Type} (H : HeckeLevi G.X A κ)
    [Fintype κ] [_regular : ∀ l, Fintype (RegularClass (H.family.levi l))]
    {J : Type} (Y : HeckeSystem G.X J) (rows : LinearParameters C N → Y.Classes)
    (I : ℝ → G.X.D.space →ₗ[ℂ] ℂ) (D₀ : HeckeDiscrete G.X) (R : HeckeRanks F E C),
    R.Below N → G.P.Separates → G.P.Rigid →
    (∀ L (h : G.X.V ⊆ L), H.Inducing G.P R (G.D.level L h) G.T.transfer.val) →
    SiteComparison.{k,v,w+1,r,0,0,w,b,d} G D₀ H I Y rows →
    RangeInputs.{k,v,r,w,m,n,q,b,d,a,u₁,u₂,u₃,o} S G M H Y rows →
    ∃ π, CountedConclusion.{k,v,r,w,m,n,q} S G M H I Y rows D₀ π

end Langlands.Endoscopy.GlobalPacket.Exhaustion
