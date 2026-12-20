import Langlands.Endoscopy.CoTempered.JacquetSwap
import Langlands.Endoscopy.CoTempered.StarPacketFamily
import Langlands.Endoscopy.CoTempered.JacquetExpansion

/-! # Case (a) for the marked occurrences of a packet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter JacquetBlocks
open scoped Classical
universe u g r i o w t v k a l h j

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}

/-- A table spectrum with a realization of the top Jacquet derivative at
all present blocks of length at least two. -/
structure JacquetTable (B : PacketTable.{t,v,k,i,g,r,o} K) (W : Type w) [DecidableEq W] where
  L : TableLabels B W
  code : Function.Injective (TableOcc.code (B := B))
  jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)
  top : ∀ σ ρ d, 2 ≤ d → (ρ,d) ∈ TableOcc.param L σ →
    Nonempty ((tableSpectrum B L code jac).Top.{w,max o t,max (r+1) g v,i,o,max g (r+1)} σ ρ d)

/-- The derivative system on the tempered occurrences of the table. -/
abbrev JacquetTable.system (T : JacquetTable B W) := (tableSpectrum B T.L T.code T.jac).system

/-- The choice of smaller marked summand at a successful derivative. The
zero-parameter endpoint can have no presentation. -/
structure JacquetLiftA (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀) (T : JacquetTable B W)
    (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L) (τ : TableOcc B) where
  Y : StarCaseData.{u,g,r,i,o,w} W
  target : (∃ (b : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
      (E : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} b.blocks T.L), Y = b.X ∧ E.occ = τ) ∨
    (Y.φ₀ = 0 ∧ TableOcc.param T.L τ = 0 ∧ Y.D.b = 1 ∧ Y.D.ambient = Y.D.residual ∧ HEq Y.D.su Y.D.eτ)
  dim : Y.dim = c.X.dim
  label : Y.block = c.X.block
  length : Y.D.b = c.X.D.b
  residual : Y.D.residual = c.X.D.residual
  generator : HEq Y.D.eτ c.X.D.eτ
  marks : (¬ B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) ∧ Y.D.su = none) ∨
    ∃ (A : JacquetMark.{u,g,r,i,o,w,max o t,j} T.system c.X D.occ)
      (A' : JacquetMark.{u,g,r,i,o,w,max o t,j} T.system Y τ),
      (¬Even c.X.D.b → (∀ e, (c.X.block,e) ∉ c.X.φ₀) →
        ∀ τ', T.system.ascend C.ρ C.d (A.T.dual A.summand) ((C.t-C.d)/2) = some τ' →
          τ' = A'.T.dual A'.summand)
  models : JacquetGamma.ModelsA c.X Y C

/-- The case (a) field of `StarPacketSteps` at a given chain. A lift is
required only after the derivative succeeds with the computed parameter. -/
def JacquetPacketAStatement : Prop :=
  JacquetCriterionStatement.{w,max o t,max (r+1) g v,i,o,max g (r+1)} →
  JacquetAscentStatement.{w,max o t} → JacquetStepAStatement.{u,g,r,i,o,w,max o t,j} →
  InitialZetaStatement → RawZetaStatement → JacquetZetaStatement.{w} →
  JacquetExpansionStatement.{u,g,r,i,o,w} → InitialTensorStatement.{u,u,w} →
  WeilSpectrumStatement.{u,u} → JacquetBlockStatement → SegmentZetaStatement →
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (C : StarChain c.X.φ₀ c.X.p₀),
    C.CaseA → ∀ (T : JacquetTable B W) (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L),
    (∀ τ, T.system.ascend C.ρ C.d D.occ ((C.t-C.d)/2) = some τ →
      TableOcc.param T.L τ = residualA c.X.φ₀ C.ρ C.d C.t C.m →
      Nonempty (JacquetLiftA.{u,g,r,i,o,w,t,v,k,a,l,h,j} c C T D τ)) →
    c.X.Smaller (StarPacketCase.X (R := R) (S := S) (W := W) (ok := ok))

end Langlands.Endoscopy.CoTempered
