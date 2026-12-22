import Langlands.Endoscopy.CoTempered.JacquetBranchA
import Langlands.Endoscopy.CoTempered.JacquetSelectionShape
import Langlands.Endoscopy.CoTempered.JacquetPacking

/-! # Full Jacquet lifting from the ordered induction and block traces -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind StandardParameter Packet JacquetBlocks
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne JacquetSegments JacquetGamma
open scoped Classical
universe u g r i o w t v k a l h f q j z s₁ s₂
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,max g r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} R S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {T : JacquetTable B W}
    {D : JacquetSwap.{u,g,max g r,i,o,w,t,v,k,h} c.blocks T.L} {τ : TableOcc B}


/-- Data for the full case at the tempered occurrence `τ`. The original
Weil basis has the prescribed dimensions. The smaller infinitesimal
comparison is used only after recovery of the removed segments and the
Arthur shape. -/
structure JacquetModelA (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} R S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀) (T : JacquetTable B W)
    (D : JacquetSwap.{u,g,max g r,i,o,w,t,v,k,h} c.blocks T.L) (τ : TableOcc B) where
  y : Key K
  p : B.Presentation y
  Z : JacquetTarget.{g,max g r,i,o,w,t,v,k,h} p T.L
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
  run : JacquetRun T C.ρ
  action : JacquetHead.Action D.dual run.U
  dual : Z.dual = D.dual
  outside : JacquetOccurrence.Outside T C.ρ D.occ
  off : ∀ j, j ≤ (C.t-C.d)/2 → ∀ σ, T.system.ascend C.ρ C.d D.occ j = some σ →
    JacquetOccurrence.Outside T C.ρ σ
  packing : JacquetOccurrence.Packing.{u,g,r,i,o,w,t,v,k,a,l,h,f,q,s₁,s₂} c C run Z
    ((B.packet Q.key).label Q.occ) Q.m₀ δ C.m ((C.t-C.d)/2)
  blocks : ∀ M : A.Selected R N Q, ok M.mark ∧ Nonempty (StarGoodBlocks M.U) ∧
    Nonempty (TemperedBlockLabels T.L (StarFactors.transportNames M.factors c.blocks.basis)
      Z.row.swap.original M.U.field₀)
  swapped : ∀ j w d, Matrix.trace ((B.block p.residual.G p.residual.field_eq
    ((B.P Z.row.swap.original).block (Z.index j))).val ((w,d),1)).val =
    Matrix.trace ((B.block p.residual.G p.residual.field_eq
      ((B.P p.residual).block j)).val ((w,1),d)).val
  comp : ∀ (H : JacquetSelection c C T Z A N Q δ C.m ((C.t-C.d)/2))
      (good : StarGoodBlocksStatement.{u,g,max g r,i,o,max u 1,t,v,k}),
    B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) →
      Nonempty (JacquetChoice.Comparison.{u,g,max g r,i,o,w,t,v,k,a,l,h,f,q,j,z} (H.choice good) D)
  basis : JacquetBasisA c C δ
  same : ∀ j ∈ Q.m₀, Q.weil j.ρ = c.mark.ordinary.weil j.ρ
  temp : SimConj (pieceValue ⟨_,c.mark.ordinary.φ⟩) (pieceValue ⟨_,Q.φ⟩)
  dim : basis.m = c.X.dim
  traces : ∀ j w, Matrix.trace ((basis.ρ (c.blocks.label j)).val (w,1)).val =
    Matrix.trace ((c.blocks.block j).φ.val (w,1)).val
  presents : B.Presents p.residual
  standard : ∃ Δ, InitialFamilyShape c.X.D.factors.F c.X.D.factors.E A.φπ₀ basis.ρ Δ
  infinitesimal : c.mark.hnt.m₀ = Q.m₀ + removed δ C.d C.m ((C.t-C.d)/2) →
    InitialFamilyShape c.X.D.factors.F c.X.D.factors.E (associatedArtinRep A.ψ₀) basis.ρ
      (initialStrings (residualA c.X.φ₀ C.ρ C.d C.t C.m)) → Infinitesimal A.factors

namespace JacquetModelA

/-- Read the smaller Arthur shape by transporting the original Weil models
on the retained labels. -/
theorem shape (good : StarGoodBlocksStatement.{u,g,max g r,i,o,max u 1,t,v,k})
    (starShape : StarShapeStatement.{u,g,max g r,i,o,w,t,v,k})
    (direct : DirectSumLStatement.{u}) (matchWeil : InitialWeilMatchStatement.{u,w})
    (H : JacquetModelA.{u,g,r,i,o,w,t,v,k,a,l,h,f,q,j,z,s₁,s₂} c C T D τ)
    (U : JacquetSelection c C T H.Z H.A H.N H.Q H.δ C.m ((C.t-C.d)/2))
    (param : TableOcc.param T.L τ = residualA c.X.φ₀ C.ρ C.d C.t C.m) :
    InitialFamilyShape c.X.D.factors.F c.X.D.factors.E (associatedArtinRep H.A.ψ₀) H.basis.ρ
      (initialStrings (residualA c.X.φ₀ C.ρ C.d C.t C.m)) := by
  have h := H.dim
  have ht := H.traces
  have hd := H.basis.second
  generalize H.basis.m = m, H.basis.ρ = ρ at h ht hd ⊢
  subst m
  have hs := U.shape good starShape direct matchWeil H.presents ρ hd ht
  rw [H.occ, param] at hs
  exact hs

set_option maxHeartbeats 800000 in
/-- The ordered projection and the full ascent determine the segment
removal. The same selection then supplies the smaller Arthur shape. -/
theorem lift (sel : JacquetSelectStatement.{u,g,max g r,i,o,t,v,k,a,l})
    (trace : JacquetTraceRowsStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h})
    (good : StarGoodBlocksStatement.{u,g,max g r,i,o,max u 1,t,v,k})
    (applyMarks : JacquetMarksStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h,f,q})
    (word : JacquetWordStatement.{f,q,max ((max g r)+1) g v}) (insert : JacquetInsertionStatement.{g,max g r,l,z,j})
    (direct : DirectSumLStatement.{u}) (ordinary : JacquetOrdinaryStatement.{u,g,max g r,i,o,w,t,v,k,a,l})
    (matchWeil : InitialWeilMatchStatement.{u,w}) (sum : InitialFamilySumStatement.{u,w})
    (starShape : StarShapeStatement.{u,g,max g r,i,o,w,t,v,k})
    (proj : JacquetProjectionStatement.{g,r,max (g+1) (r+1) v})
    (criterion : JacquetCriterionStatement.{w,max o t,max ((max g r)+1) g v,i,o,max g ((max g r)+1)})
    (H : JacquetModelA.{u,g,r,i,o,w,t,v,k,a,l,h,f,q,j,z,s₁,s₂} c C T D τ)
    (ha : C.CaseA) (hit : T.system.ascend C.ρ C.d D.occ ((C.t-C.d)/2) = some τ)
    (param : TableOcc.param T.L τ = residualA c.X.φ₀ C.ρ C.d C.t C.m) :
    Nonempty (JacquetLiftA.{u,g,max g r,i,o,w,t,v,k,a,l,h,o} c C T D τ) := by
  have crit := criterion T.spectrum (fun σ b n _ _ => TableOcc.gen_sq T.L σ b n) T.top
  have act' : JacquetHead.Action H.Z.dual H.run.U := by rw [H.dual]; exact H.action
  let recov := JacquetOccurrence.Packing.recoveryA.{u,g,r,i,o,w,t,v,k,a,l,h,f,q,s₁,s₂}
    (D := D) (c := c) (C := C) (T := T) (Z := H.Z) (L := H.run) H.packing proj crit H.action act' ha (by rw [H.occ]; exact hit) H.outside H.off
  have hm : 0 < C.m := Multiset.count_pos.mpr (C.mem C.d le_rfl C.dt rfl)
  have keep : Retains c.X.φ₀ (TableOcc.param T.L H.Z.occ) := by
    rw [H.occ,param]
    exact retainsA C
  obtain ⟨U⟩ := JacquetSelection.select (C := C) (T := T) (Z := H.Z) (A := H.A) (Q := H.Q)
    sel trace H.range H.realization H.inputs H.line hm recov H.blocks H.swapped keep
  let P := U.choice good
  have hp : P.b.X.φ₀ = residualA c.X.φ₀ C.ρ C.d C.t C.m := by rw [P.param,H.occ,param]
  have hs := JacquetModelA.shape.{u,g,r,i,o,w,t,v,k,a,l,h,f,q,j,z,s₁,s₂}
    (c := c) (C := C) (T := T) (D := D) (τ := τ) good starShape direct matchWeil H U param
  obtain ⟨Δ,std⟩ := H.standard
  rw [← H.occ]
  exact P.liftA ha applyMarks word insert (H.comp U good) direct ordinary matchWeil sum H.basis
    H.same H.temp (by rw [hp]; exact hs) Δ std (by rw [P.factors]; exact H.infinitesimal U.parts hs)

set_option maxHeartbeats 800000 in
/-- Case (a) in the scalar induction, including the alternative of an empty
residual parameter and an Arthur block of length one on the GL side. -/
theorem even (sel : JacquetSelectStatement.{u,g,max g r,i,o,t,v,k,a,l})
    (trace : JacquetTraceRowsStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h})
    (good : StarGoodBlocksStatement.{u,g,max g r,i,o,max u 1,t,v,k})
    (applyMarks : JacquetMarksStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h,f,q})
    (word : JacquetWordStatement.{f,q,max ((max g r)+1) g v}) (insert : JacquetInsertionStatement.{g,max g r,l,z,j})
    (direct : DirectSumLStatement.{u}) (ordinary : JacquetOrdinaryStatement.{u,g,max g r,i,o,w,t,v,k,a,l})
    (matchWeil : InitialWeilMatchStatement.{u,w}) (sum : InitialFamilySumStatement.{u,w})
    (starShape : StarShapeStatement.{u,g,max g r,i,o,w,t,v,k})
    (proj : JacquetProjectionStatement.{g,r,max (g+1) (r+1) v})
    (criterion : JacquetCriterionStatement.{w,max o t,max ((max g r)+1) g v,i,o,max g ((max g r)+1)})
    (ambient : JacquetAmbientStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h})
    (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} R S W ok) (P : c.X.Parabolics)
    (T : JacquetTable B W) (D : JacquetSwap.{u,g,max g r,i,o,w,t,v,k,h} c.blocks T.L)
    (inputs : ¬ c.X.Almost P → ∀ C : StarChain c.X.φ₀ c.X.p₀, C.CaseA →
      ∀ τ, T.system.ascend C.ρ C.d D.occ ((C.t-C.d)/2) = some τ →
        TableOcc.param T.L τ = residualA c.X.φ₀ C.ρ C.d C.t C.m →
        Nonempty (JacquetModelA.{u,g,r,i,o,w,t,v,k,a,l,h,f,q,j,z,s₁,s₂} c C T D τ) ∨
        Nonempty (JacquetEndpoint.Boundary.{u,g,max g r,i,o,w,t,v,k,a,l,h,f,q,j,z} c C T D)) :
    ¬ c.X.Almost P → ∀ (C : StarChain c.X.φ₀ c.X.p₀), C.CaseA →
      ∀ τ, T.system.ascend C.ρ C.d D.occ ((C.t-C.d)/2) = some τ →
        TableOcc.param T.L τ = residualA c.X.φ₀ C.ρ C.d C.t C.m →
        Nonempty (JacquetLiftA.{u,g,max g r,i,o,w,t,v,k,a,l,h,o} c C T D τ) := by
  intro h C ha τ hit param
  rcases inputs h C ha τ hit param with ⟨⟨H⟩⟩ | ⟨⟨H⟩⟩
  · exact JacquetModelA.lift.{u,g,r,i,o,w,t,v,k,a,l,h,f,q,j,z,s₁,s₂}
      (c := c) (C := C) (T := T) (D := D) (τ := τ) sel trace good applyMarks word insert direct ordinary matchWeil sum starShape proj criterion H ha hit param
  · exact JacquetEndpoint.Boundary.lift.{u,g,max g r,i,o,w,t,v,k,a,l,h,f,q,j,z} H criterion ambient word insert direct ordinary matchWeil sum hit param

end JacquetModelA
end Langlands.Endoscopy.CoTempered
