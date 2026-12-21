import Langlands.Endoscopy.CoTempered.JacquetSelection
import Langlands.Endoscopy.CoTempered.JacquetZero

/-! # The full Jacquet step at the actual derivative occurrence -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind StandardParameter Packet JacquetBlocks
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne JacquetSegments JacquetGamma
open scoped Classical
universe u g r i o w t v k a l h f q j z s₁ s₂ s₃
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {T : JacquetTable B W}
    {D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L} {τ : TableOcc B}

/-- Packet alternative in case (a). The smaller ordinary and Arthur parameters
are given in the common basis. The comparison uses the selected packet at
the specified target with its assigned duality. -/
structure JacquetInputsA (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok)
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
    Q.m₀ δ C.d C.m ((C.t-C.d)/2)
  blocks : ∀ M : A.Selected R N Q, ok M.mark ∧ Nonempty (StarGoodBlocks M.U) ∧
    Nonempty (TemperedBlockLabels T.L (StarFactors.transportNames M.factors c.blocks.basis)
      Z.row.swap.original M.U.field₀)
  swapped : ∀ j w d, Matrix.trace ((B.block p.residual.G p.residual.field_eq
    ((B.P Z.row.swap.original).block (Z.index j))).val ((w,d),1)).val =
    Matrix.trace ((B.block p.residual.G p.residual.field_eq
      ((B.P p.residual).block j)).val ((w,1),d)).val
  comp : ∀ (H : JacquetSelection c C T Z A N Q δ C.m ((C.t-C.d)/2))
      (good : StarGoodBlocksStatement.{u,g,r,i,o,max u 1,t,v,k}),
    B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) →
      Nonempty (JacquetChoice.Comparison.{u,g,r,i,o,w,t,v,k,a,l,h,f,q,j,z} (H.choice good) D)
  basis : JacquetBasisA c C δ
  same : ∀ j ∈ Q.m₀, Q.weil j.ρ = c.mark.ordinary.weil j.ρ
  temp : SimConj (pieceValue ⟨_,c.mark.ordinary.φ⟩) (pieceValue ⟨_,Q.φ⟩)
  arthur : InitialFamilyShape c.X.D.factors.F c.X.D.factors.E
    (associatedArtinRep A.ψ₀) basis.ρ (initialStrings (residualA c.X.φ₀ C.ρ C.d C.t C.m))
  Δ : Multiset (W × ℤ × ℕ)
  standard : InitialFamilyShape c.X.D.factors.F c.X.D.factors.E A.φπ₀ basis.ρ Δ
  infinitesimal : Infinitesimal A.factors

namespace JacquetInputsA

/-- The full string in a packet presentation, keeping the inducing occurrence fixed. -/
theorem lift (sel : JacquetSelectStatement.{u,g,r,i,o,t,v,k,a,l})
    (trace : JacquetTraceRowsStatement.{u,g,r,i,o,w,t,v,k,a,l,h})
    (good : StarGoodBlocksStatement.{u,g,r,i,o,max u 1,t,v,k})
    (applyMarks : JacquetMarksStatement.{u,g,r,i,o,w,t,v,k,a,l,h,f,q})
    (word : JacquetWordStatement.{f,q,max (r+1) g v}) (insert : JacquetInsertionStatement.{g,r,l,z,j})
    (direct : DirectSumLStatement.{u}) (ordinary : JacquetOrdinaryStatement.{u,g,r,i,o,w,t,v,k,a,l})
    (matchWeil : InitialWeilMatchStatement.{u,w}) (sum : InitialFamilySumStatement.{u,w})
    (H : JacquetInputsA.{u,g,r,i,o,w,t,v,k,a,l,h,f,q,j,z,s₁,s₂,s₃} c C T D τ)
    (ha : C.CaseA) (param : TableOcc.param T.L τ = residualA c.X.φ₀ C.ρ C.d C.t C.m) :
    Nonempty (JacquetLiftA.{u,g,r,i,o,w,t,v,k,a,l,h,o} c C T D τ) := by
  have hm : 0 < C.m := Multiset.count_pos.mpr (C.mem C.d le_rfl C.dt rfl)
  have keep : Retains c.X.φ₀ (TableOcc.param T.L H.Z.occ) := by
    rw [H.occ,param]
    exact retainsA C
  obtain ⟨U⟩ := JacquetSelection.select (C := C) (T := T) (Z := H.Z) (A := H.A) (Q := H.Q)
    sel trace H.range H.realization H.inputs H.line hm H.recov H.blocks H.swapped keep
  let P := U.choice good
  have hp : P.b.X.φ₀ = residualA c.X.φ₀ C.ρ C.d C.t C.m := by rw [P.param,H.occ,param]
  rw [← H.occ]
  exact P.liftA ha applyMarks word insert (H.comp U good) direct ordinary matchWeil sum H.basis
    H.same H.temp (by rw [hp]; exact H.arthur) H.Δ H.standard
    (by rw [P.factors]; exact H.infinitesimal)

/-- Case (a) for scalar induction. The empty endpoint also admits a lift
without a smaller packet presentation. -/
theorem even (sel : JacquetSelectStatement.{u,g,r,i,o,t,v,k,a,l})
    (trace : JacquetTraceRowsStatement.{u,g,r,i,o,w,t,v,k,a,l,h})
    (good : StarGoodBlocksStatement.{u,g,r,i,o,max u 1,t,v,k})
    (applyMarks : JacquetMarksStatement.{u,g,r,i,o,w,t,v,k,a,l,h,f,q})
    (word : JacquetWordStatement.{f,q,max (r+1) g v}) (insert : JacquetInsertionStatement.{g,r,l,z,j})
    (direct : DirectSumLStatement.{u}) (ordinary : JacquetOrdinaryStatement.{u,g,r,i,o,w,t,v,k,a,l})
    (matchWeil : InitialWeilMatchStatement.{u,w}) (sum : InitialFamilySumStatement.{u,w})
    (criterion : JacquetCriterionStatement.{w,max o t,max (r+1) g v,i,o,max g (r+1)})
    (ambient : JacquetAmbientStatement.{u,g,r,i,o,w,t,v,k,a,l,h})
    (c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok) (P : c.X.Parabolics)
    (T : JacquetTable B W) (D : JacquetSwap.{u,g,r,i,o,w,t,v,k,h} c.blocks T.L)
    (inputs : ¬ c.X.Almost P → ∀ C : StarChain c.X.φ₀ c.X.p₀, C.CaseA →
      ∀ τ, T.system.ascend C.ρ C.d D.occ ((C.t-C.d)/2) = some τ →
        TableOcc.param T.L τ = residualA c.X.φ₀ C.ρ C.d C.t C.m →
        Nonempty (JacquetInputsA.{u,g,r,i,o,w,t,v,k,a,l,h,f,q,j,z,s₁,s₂,s₃} c C T D τ) ∨
        Nonempty (JacquetEndpoint.Boundary.{u,g,r,i,o,w,t,v,k,a,l,h,f,q,j,z} c C T D)) :
    ¬ c.X.Almost P → ∀ (C : StarChain c.X.φ₀ c.X.p₀), C.CaseA →
      ∀ τ, T.system.ascend C.ρ C.d D.occ ((C.t-C.d)/2) = some τ →
        TableOcc.param T.L τ = residualA c.X.φ₀ C.ρ C.d C.t C.m →
        Nonempty (JacquetLiftA.{u,g,r,i,o,w,t,v,k,a,l,h,o} c C T D τ) := by
  intro h C ha τ hit param
  rcases inputs h C ha τ hit param with ⟨⟨H⟩⟩ | ⟨⟨H⟩⟩
  · exact lift sel trace good applyMarks word insert direct ordinary matchWeil sum H ha param
  · exact H.lift criterion ambient word insert direct ordinary matchWeil sum hit param

end JacquetInputsA
end Langlands.Endoscopy.CoTempered
