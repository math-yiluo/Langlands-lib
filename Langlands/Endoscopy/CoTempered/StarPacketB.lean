import Langlands.Endoscopy.CoTempered.JacquetPacketA
import Langlands.Endoscopy.CoTempered.JacquetSpectrumB

/-! # The odd-multiplicity step on the packet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind JacquetBlocks
open Langlands.LocalFactor CommonClosure NonabelianSystem.DeligneHenniart
open scoped Classical
universe u g r i o w t v k a l h j

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}

/-- The Jacquet spectrum underlying the table. -/
abbrev JacquetTable.spectrum (T : JacquetTable B W) := tableSpectrum B T.L T.code T.jac

/-- Realize the penultimate derivative when the top power vanishes at odd multiplicity. -/
def JacquetTable.Previous (T : JacquetTable B W) : Prop :=
  ∀ σ ρ d, 2 ≤ d → Odd ((T.spectrum.param σ).count (ρ,d)) →
    T.spectrum.power ρ d σ ((T.spectrum.param σ).count (ρ,d)) = 0 →
    Nonempty (T.spectrum.OddPrevious σ ρ d)

/-- The two parameter splittings in §7.5, with their common pair of end weights. -/
structure StarChangeB (X Y : StarData.{u,g,r,i,o}) where
  /-- The dimension of `ψ₀'`. -/
  n' : ℕ
  /-- `ψ₀' = φ̂₀'`. -/
  ψ₀' : ARep nonarchimedean (weilSubgroup X.factors.F X.factors.E) n'
  /-- The L-parameter of `π₀'`. -/
  φπ₀' : LRep nonarchimedean (weilSubgroup X.factors.F X.factors.E) n'
  /-- Only `ψ₀` and `φ_{π₀}` change. -/
  factors : Y.factors = { X.factors with n := n', ψ₀ := ψ₀', φπ₀ := φπ₀' }
  kK : ℕ
  kP : ℕ
  kM : ℕ
  kQ : ℕ
  /-- The common part of `φ_{ψ₀}` and `φ_{ψ₀'}`. -/
  K : LRep nonarchimedean (weilSubgroup X.factors.F X.factors.E) kK
  /-- `φ` of `(ρ₁ ⊠ S₁ ⊠ S_{2x+1})^{⊕ m-1}`. -/
  Pup : LRep nonarchimedean (weilSubgroup X.factors.F X.factors.E) kP
  /-- `φ` of `(ρ₁ ⊠ S₁ ⊠ S_{2x-1})^{⊕ m-1}`. -/
  Plow : LRep nonarchimedean (weilSubgroup X.factors.F X.factors.E) kM
  /-- `(ρ₁(|·|^x ⊕ |·|^{-x}) ⊠ S₁)^{⊕ m-1}`. -/
  Q : LRep nonarchimedean (weilSubgroup X.factors.F X.factors.E) kQ
  split : IsBlockSum (associatedArtinRep X.factors.ψ₀) K Pup
  split' : IsBlockSum (associatedArtinRep ψ₀') K Plow
  /-- `S_{2x+1}|_{diag} = |·|^x ⊕ S_{2x-1}|_{diag} ⊕ |·|^{-x}`. -/
  splitP : IsBlockSum Pup Plow Q
  /-- Corollary C.5.2: `φ_{π₀} = φ_{π₀'} ⊕ (ρ₁(|·|^x ⊕ |·|^{-x}) ⊠ S₁)^{⊕ m-1}`. -/
  splitL : IsBlockSum X.factors.φπ₀ φπ₀' Q

/-- A lift of the output of the derivative to a smaller marked packet. The
Weil dimensions only have to agree on the new parameter. -/
structure StarLiftB (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀) (T : JacquetTable B W)
    (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L) (τ : TableOcc B) where
  b : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok
  E : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} b.blocks T.L
  target : E.occ = τ
  change : StarChangeB c.X.D b.X.D
  dim : ∀ z ∈ b.X.φ₀, b.X.dim z.1 = c.X.dim z.1
  label : b.X.block = c.X.block
  residual : b.X.D.residual = c.X.D.residual
  generator : HEq b.X.D.eτ c.X.D.eτ
  same : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) ↔
    B.C.goodType (B.P b.key).group (b.pres.gl b.T.j)
  marks : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) →
    ∃ (A : JacquetMark.{u,g,r,i,o,w,max o t,j} T.system c.X D.occ)
      (A' : JacquetMark.{u,g,r,i,o,w,max o t,j} T.system b.X E.occ),
      ¬Even c.X.D.b → (∀ e, (c.X.block,e) ∉ c.X.φ₀) →
        T.spectrum.prev C.ρ C.d (A.T.dual A.summand) = some (A'.T.dual A'.summand)

/-- The case (b) field of the induction, asking for a lift only at the
computed block multiset and the actual derivative of order `m - 1`. -/
def StarPacketBStatement : Prop :=
  JacquetCriterionStatement.{w,max o t,max (r+1) g v,i,o,max g (r+1)} →
  JacquetOddRuleStatement.{w,max o t,max (r+1) g v,i,o,max g (r+1)} →
  JacquetCaseBStatement.{u,g,r,i,o,w,max o t,j} → SumGammaStatement.{u,u} →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (C : StarChain c.X.φ₀ c.X.p₀),
    C.CaseB → ∀ (T : JacquetTable B W) (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L),
    T.Previous →
    (∀ τ, T.spectrum.prev C.ρ C.d D.occ = some τ →
      TableOcc.param T.L τ = residualB c.X.φ₀ C.ρ C.d C.m →
      Nonempty (StarLiftB.{u,g,r,i,o,w,t,v,k,a,l,h,j} c C T D τ)) →
    c.X.Smaller (StarPacketCase.X (R := R) (S := S) (W := W) (ok := ok))

end Langlands.Endoscopy.CoTempered
