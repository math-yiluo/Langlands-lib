import Langlands.Endoscopy.GlobalPacket.Exhaustion.StableFactors
import Langlands.Endoscopy.GlobalPacket.Exhaustion.LowerInduction
import Langlands.Endoscopy.GlobalPacket.Exhaustion.PrincipalSystem
import Langlands.Endoscopy.GlobalPacket.Exhaustion.LocalAssembly

/-! # Matching on the grouped components of absent parameters -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 7200
set_option maxHeartbeats 7000000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe u v p r g d w m n

/-- The proper part of the endoscopic system at the parameter radii. -/
def FactoredRows {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient E)] {N : ℕ} {c : E ≃+* E}
    {C : CuspidalData.{u}} {T : Target F N E c} (S : Source T C)
    (G : HeckeSimple F E C N) (R : HeckeRanks F E C)
    {J : Type} (B : HeckeSystem G.X J) (W : LinearParameters C N → B.Classes) : Prop :=
  ∀ ψ, S.Absent ψ → ∃ σ : ∀ e, HeckeData.Symmetries F (B.Y e).G,
    (∀ f : G.X.D.space, f.val ∈ G.X.D.symmetric G.σ →
      ∀ e, ∃ y : (B.Y e).D.space, y.val ∈ (B.Y e).D.symmetric (σ e) ∧ (B.M e).Matches f y) ∧
    ∀ e, StableFactors S G.P R (G.P.t ψ) (Y := B.Y e) (σ e)
      (G.T.transfer.val ∘ (B.M e).T.transfer.val) (W ψ e)

/-- At an absent label the invariant and principal stable components agree
under the proper class identity. Given principal support, obtain transfer
for the combined system without requiring coefficientwise vanishing. -/
def AbsentComponentsStatement : Prop :=
  StableFactorsStatement.{u} → ProductRangeStatement.{u} → BlockCancellationStatement →
  LowerInductionStatement.{u} → ResidualSupportStatement.{u} →
  ∀ {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient E)] {N : ℕ} {c : E ≃+* E}
    {C : CuspidalData.{u}} {T : Target F N E c} (S : Source T C)
    (G : HeckeSimple F E C N) (R : HeckeRanks F E C)
    {J : Type} (B : HeckeSystem G.X J) (W : LinearParameters C N → B.Classes),
    R.Below N → G.P.Separates → G.P.Rigid → FactoredRows S G R B W →
    (∀ ψ, S.Absent ψ → B.ClassIdentity G.T.transfer.val
      (G.invariant (G.P.t ψ) - G.stable (G.P.t ψ)) (W ψ) →
      ∀ f : G.X.D.space, f.val ∈ G.X.D.symmetric G.σ →
        G.X.component G.T.transfer.val (G.invariant (G.P.t ψ)) (G.P.c ψ) f =
          G.X.component G.T.transfer.val (G.stable (G.P.t ψ)) (G.P.c ψ) f) ∧
    (StableSupport S G → ∀ (P : PrincipalMatching G.X)
      {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
      [MeasurableSpace A] [BorelSpace A] {κ : Type} (H : HeckeLevi G.X A κ)
      [Fintype κ] [_regular : ∀ l, Fintype (RegularClass (H.family.levi l))],
      (∀ L (h : G.X.V ⊆ L), LowerInducing S G R H (G.D.level L h)) →
      ∀ ψ, S.Absent ψ → ∀ M : LocalPacket.{v,p,r,g,d,w} G.X,
        IsEmpty M.C → (∀ x : M.Γ, x + x = 0) →
        (∀ L, G.X.V ⊆ L → M.S₀ ⊆ L →
          ∃ (O : ↥((P.system B).active L) → Type m) (_ : ∀ e, Group (O e))
            (_ : ∀ e, Finite (O e)) (order : ↥((P.system B).active L) → ℕ),
            ∀ e : (P.system B).active L,
              (P.system B).iota e.val = (order e : ℂ)⁻¹ * (Nat.card (O e) : ℂ)⁻¹) →
        M.Transfers.{v,p,r,g,d,w,m,n} G.D G.T.transfer.val (G.P.t ψ) (G.P.c ψ)
          H (P.system B) (P.rows B (G.stable (G.P.t ψ)) (W ψ)) G.σ)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
