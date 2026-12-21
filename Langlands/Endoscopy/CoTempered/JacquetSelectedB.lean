import Langlands.Endoscopy.CoTempered.JacquetChoiceB
import Langlands.Endoscopy.CoTempered.JacquetSelection

/-! # The case (b) branch from a selection with the target's duality -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet StandardParameter
open Langlands.LocalFactor CommonClosure JacquetSegments JacquetInsertion
open scoped Classical
universe u g r i o w t v k a l h f q j z s₁ s₂ s₃
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}

/-- The data of case (b) at an output `τ` of the derivative: a residual inducing
occurrence whose tempered occurrence is `τ`, the inputs of `JacquetSelection.select`
at the removal of `C.m - 1` short segments (except the retention of blocks, which
follows from the computed parameter), the same-type comparison for the choice
constructed from every selection when the type is good, and the Weil and ordinary
inputs of `JacquetChoice.liftB`. -/
structure JacquetSelectedB (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀) (T : JacquetTable B W)
    (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L) (τ : TableOcc B) where
  y : Key K
  p : B.Presentation y
  Z : JacquetTarget.{g,r,i,o,w,t,v,k,h} p T.L
  occ : Z.occ = τ
  A : JacquetRank c.T p
  cat : BlockTraceCatalog B
  N : p.Counts
  Q : StarSource (A.inducing cat) S Z.inducing
  δ : Λ
  range : StandardRange B
  realization : R.Realizes p N
  inputs : ExistenceInputs N S Q.ρ c.X.D.factors.a c.X.D.factors.b
  line : Q.ρ = c.mark.ρ
  recov : JacquetRecovery.{g,r,l,s₁,s₂,s₃} S
    (c.X.D.inducing.packet.label c.X.D.inducing.occ) ((B.packet Q.key).label Q.occ)
    Q.m₀ δ C.d (C.m - 1) 0
  blocks : ∀ M : A.Selected R N Q, ok M.mark ∧ Nonempty (StarGoodBlocks M.U) ∧
    Nonempty (TemperedBlockLabels T.L (StarFactors.transportNames M.factors c.blocks.basis)
      Z.row.swap.original M.U.field₀)
  swapped : ∀ j w d, Matrix.trace ((B.block p.residual.G p.residual.field_eq
    ((B.P Z.row.swap.original).block (Z.index j))).val ((w,d),1)).val =
    Matrix.trace ((B.block p.residual.G p.residual.field_eq
      ((B.P p.residual).block j)).val ((w,1),d)).val
  comp : ∀ (H : JacquetSelection c C T Z A N Q δ (C.m - 1) 0)
    (good : StarGoodBlocksStatement.{u,g,r,i,o,max u 1,t,v,k}),
    B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) →
    Nonempty (JacquetChoice.Comparison.{u,g,r,i,o,w,t,v,k,a,l,h,f,q,j,z} (H.choice good) D)
  r₁ : W → ℕ
  r₂ : W → ℕ
  ρ : ∀ z, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (r₁ z)
  ρ' : ∀ z, LRep nonarchimedean (weilSubgroup c.X.D.factors.F c.X.D.factors.E) (r₂ z)
  onLine : JacquetOrdinary.OnLine c δ C.ρ ρ
  same : ∀ j ∈ Q.m₀, Q.weil j.ρ = c.mark.ordinary.weil j.ρ
  temp : SimConj (pieceValue ⟨_,c.mark.ordinary.φ⟩) (pieceValue ⟨_,Q.φ⟩)
  shape : InitialFamilyShape c.X.D.factors.F c.X.D.factors.E
    (associatedArtinRep c.X.D.factors.ψ₀) ρ (initialStrings c.X.φ₀)
  shape' : InitialFamilyShape c.X.D.factors.F c.X.D.factors.E (associatedArtinRep A.ψ₀) ρ'
    (initialStrings (JacquetBlocks.residualB c.X.φ₀ C.ρ C.d C.m))
  bases : ∀ z ∈ JacquetBlocks.residualB c.X.φ₀ C.ρ C.d C.m,
    SimConj (weilValues (ρ z.1)) (weilValues (ρ' z.1))

namespace JacquetSelectedB
variable {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {T : JacquetTable B W}
    {D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L} {τ : TableOcc B}

/-- In case (b), the data at an output `τ` of the derivative with the computed
parameter give the lift of `τ`. -/
theorem lift (sel : JacquetSelectStatement.{u,g,r,i,o,t,v,k,a,l})
    (trace : JacquetTraceRowsStatement.{u,g,r,i,o,w,t,v,k,a,l,h})
    (good : StarGoodBlocksStatement.{u,g,r,i,o,max u 1,t,v,k})
    (applyMarks : JacquetMarksStatement.{u,g,r,i,o,w,t,v,k,a,l,h,f,q})
    (word : JacquetWordStatement.{f,q,max (r+1) g v})
    (insert : JacquetInsertionStatement.{g,r,l,z,j})
    (matchWeil : InitialWeilMatchStatement.{u,w}) (direct : DirectSumLStatement.{u})
    (ordinary : JacquetOrdinaryStatement.{u,g,r,i,o,w,t,v,k,a,l})
    (H : JacquetSelectedB.{u,g,r,i,o,w,t,v,k,a,l,h,f,q,j,z,s₁,s₂,s₃} c C T D τ)
    (hb : C.CaseB) (prev : T.Previous)
    (param : TableOcc.param T.L τ = JacquetBlocks.residualB c.X.φ₀ C.ρ C.d C.m) :
    Nonempty (StarLiftB.{u,g,r,i,o,w,t,v,k,a,l,h,o} c C T D τ) := by
  have retains : JacquetBlocks.Retains c.X.φ₀ (TableOcc.param T.L H.Z.occ) := by
    rw [H.occ, param]
    exact JacquetBlocks.retainsB C hb
  obtain ⟨M⟩ := JacquetSelection.select sel trace H.range H.realization H.inputs
    H.line (Nat.sub_pos_of_lt hb.2.2.1) H.recov H.blocks H.swapped retains
  have hL := (M.choice good).liftB applyMarks word insert matchWeil direct ordinary hb prev
    (H.comp M good) H.onLine H.same H.temp H.shape H.shape' H.bases
  rw [H.occ] at hL
  exact hL

/-- The case (b) field `StarBranchInputs.odd`: at every output of the derivative
with the computed parameter, the data of case (b) give the lift. -/
theorem odd (sel : JacquetSelectStatement.{u,g,r,i,o,t,v,k,a,l})
    (trace : JacquetTraceRowsStatement.{u,g,r,i,o,w,t,v,k,a,l,h})
    (good : StarGoodBlocksStatement.{u,g,r,i,o,max u 1,t,v,k})
    (applyMarks : JacquetMarksStatement.{u,g,r,i,o,w,t,v,k,a,l,h,f,q})
    (word : JacquetWordStatement.{f,q,max (r+1) g v})
    (insert : JacquetInsertionStatement.{g,r,l,z,j})
    (matchWeil : InitialWeilMatchStatement.{u,w}) (direct : DirectSumLStatement.{u})
    (ordinary : JacquetOrdinaryStatement.{u,g,r,i,o,w,t,v,k,a,l})
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (P : c.X.Parabolics)
    (T : JacquetTable B W) (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L)
    (prev : T.Previous)
    (inputs : ¬ c.X.Almost P → ∀ (C : StarChain c.X.φ₀ c.X.p₀), C.CaseB →
      ∀ τ, T.spectrum.prev C.ρ C.d D.occ = some τ →
        TableOcc.param T.L τ = JacquetBlocks.residualB c.X.φ₀ C.ρ C.d C.m →
        Nonempty (JacquetSelectedB.{u,g,r,i,o,w,t,v,k,a,l,h,f,q,j,z,s₁,s₂,s₃} c C T D τ)) :
    ¬ c.X.Almost P → ∀ (C : StarChain c.X.φ₀ c.X.p₀), C.CaseB →
      ∀ τ, T.spectrum.prev C.ρ C.d D.occ = some τ →
        TableOcc.param T.L τ = JacquetBlocks.residualB c.X.φ₀ C.ρ C.d C.m →
        Nonempty (StarLiftB.{u,g,r,i,o,w,t,v,k,a,l,h,o} c C T D τ) := by
  intro almost C hb τ hτ param
  obtain ⟨H⟩ := inputs almost C hb τ hτ param
  exact H.lift sel trace good applyMarks word insert matchWeil direct ordinary hb prev param

end JacquetSelectedB
end Langlands.Endoscopy.CoTempered
