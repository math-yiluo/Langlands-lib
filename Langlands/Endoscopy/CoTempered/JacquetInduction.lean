import Langlands.Endoscopy.CoTempered.JacquetModelA
import Langlands.Endoscopy.CoTempered.JacquetModelB
import Langlands.Endoscopy.CoTempered.JacquetBasis
import Langlands.Endoscopy.CoTempered.JacquetLambda
import Langlands.Endoscopy.CoTempered.JacquetComparison

/-! # Jacquet induction models from the two packet rows and the original parameters -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind StandardParameter Packet JacquetBlocks
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne JacquetSegments JacquetGamma
open Langlands.MoeglinWaldspurger MixedPoints MixedOccurrence MixedEndpoint
open scoped Classical
universe u g r i o w t v k a l h f q j z s₁ s₂
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,max g r,o,a} B}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ} {R : J.Operators}
    {W : Type w} [DecidableEq W] {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} R S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {T : JacquetTable B W}
    {D : JacquetSwap.{u,g,max g r,i,o,w,t,v,k,h} c.blocks T.L} {τ : TableOcc B}


/-- Representation data at the smaller occurrence. Both branches use the
same action and duality for recovery and comparison. The two rows and
negative chains enter only in good type, and the additional product model
only when the odd GL line is absent. -/
structure JacquetInduction (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} R S W ok)
    (C : StarChain c.X.φ₀ c.X.p₀) (T : JacquetTable B W)
    (D : JacquetSwap.{u,g,max g r,i,o,w,t,v,k,h} c.blocks T.L) (τ : TableOcc B)
    (m n : ℕ) where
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
  packing : JacquetOccurrence.Packing.{u,g,r,i,o,w,t,v,k,a,l,h,f,q,s₁,s₂} c C run Z
    ((B.packet Q.key).label Q.occ) Q.m₀ δ m n
  blocks : ∀ M : A.Selected R N Q, ok M.mark ∧ Nonempty (StarGoodBlocks M.U) ∧
    Nonempty (TemperedBlockLabels T.L (StarFactors.transportNames M.factors c.blocks.basis)
      Z.row.swap.original M.U.field₀)
  swapped : ∀ j w d, Matrix.trace ((B.block p.residual.G p.residual.field_eq
    ((B.P Z.row.swap.original).block (Z.index j))).val ((w,d),1)).val =
    Matrix.trace ((B.block p.residual.G p.residual.field_eq
      ((B.P p.residual).block j)).val ((w,1),d)).val
  rows : ∀ (H : JacquetSelection c C T Z A N Q δ m n)
      (good : StarGoodBlocksStatement.{u,g,max g r,i,o,max u 1,t,v,k}),
    B.C.goodType (B.P c.key).group (c.pres.gl c.T.j) →
    Nonempty (JacquetRow c T D) ∧ Nonempty (JacquetRow (H.choice good).b T (H.choice good).E) ∧
    Nonempty (JacquetLineData.{u,g,max g r,i,o,w,t,v,k,a,l,h,f,q} c T D) ∧
    Nonempty (JacquetLineData.{u,g,max g r,i,o,w,t,v,k,a,l,h,f,q}
      (H.choice good).b T (H.choice good).E) ∧
    (¬Even c.X.D.b → (∀ e, (c.X.block,e) ∉ c.X.φ₀) →
      JacquetProduct.Realized.{u,g,max g r,i,o,w,t,v,k,a,l,f,q,j,z}
        c (H.choice good).b C run Q.m₀ δ m n)
  present : B.Presents c.pres.residual
  presents : B.Presents p.residual
  source : matrixConstituents (c.mark.ordinary.weil δ) = {c.blocks.basis C.ρ}
  same : ∀ j ∈ Q.m₀, Q.weil j.ρ = c.mark.ordinary.weil j.ρ
  temp : SimConj (pieceValue ⟨_,c.mark.ordinary.φ⟩) (pieceValue ⟨_,Q.φ⟩)

namespace JacquetInduction

-- Some projections use only maxima of the universes needed separately by the other rules.
set_option linter.checkUnivs false in
/-- General statements used at both ranks and for the two bottom orders. -/
structure Rules : Prop where
  labels : SwapLabelsStatement.{t,v,k,i,g,max g r,o}
  ambient : JacquetAmbientStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h}
  chains : JacquetChainsStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h,f,q}
  criterion : JacquetCriterionStatement.{w,max o t,max ((max g r)+1) g v,i,o,max g ((max g r)+1)}
  negative : HNTNegativeStatement.{f,q,w,max o t,max ((max g r)+1) g v,i,o,max g ((max g r)+1)}
  points : MixedPointsStatement.{f,q}
  runs : HNTRunsStatement.{f,q}
  hnt : HNTChainsStatement.{f,q,w,max o t,o}
  central : JacquetCentralStatement.{u,g,max g r,i,o,w,t,v,k,a,l}
  transport : JacquetRunStatement.{u,g,max g r,i,o,w,t,v,k,a,l,h}
  odd : JacquetOddRuleStatement.{w,max o t,max ((max g r)+1) g v,i,o,max g ((max g r)+1)}
  proj : JacquetProjectionStatement.{g,r,max (g+1) (r+1) v}

variable {m n : ℕ}
    (H : JacquetInduction.{u,g,r,i,o,w,t,v,k,a,l,h,f,q,j,z,s₁,s₂} c C T D τ m n)
    (rules : Rules.{u,g,r,i,o,w,t,v,k,a,l,h,f,q})

include rules in
/-- The good-type comparison follows from the two assigned rows. -/
theorem comparison (U : JacquetSelection c C T H.Z H.A H.N H.Q H.δ m n)
    (good : StarGoodBlocksStatement.{u,g,max g r,i,o,max u 1,t,v,k})
    (same : B.C.goodType (B.P c.key).group (c.pres.gl c.T.j)) :
    Nonempty (JacquetChoice.Comparison.{u,g,max g r,i,o,w,t,v,k,a,l,h,f,q,j,z} (U.choice good) D) := by
  obtain ⟨⟨big⟩,⟨small⟩,⟨first⟩,⟨last⟩,product⟩ := H.rows U good same
  exact U.comparison good rules.labels rules.ambient rules.chains rules.criterion rules.negative
    rules.points rules.runs rules.hnt rules.central rules.transport rules.odd same big small first last
    H.run H.action H.dual product

/-- The original tempered shape and the two labels of each original
segment. These data are independent of the choice of the smaller row. -/
structure Original (c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} R S W ok)
    (U : c.blocks.WeilFamily) where
  infinitesimal : Infinitesimal c.X.D.factors
  Δ : Multiset (W × ℤ × ℕ)
  tempered : InitialFamilyShape c.X.D.factors.F c.X.D.factors.E c.mark.ordinary.φ U.rep Δ
  lab : HalfSegment Λ → W × ℤ × ℕ+
  dlab : HalfSegment Λ → W × ℤ × ℕ+
  direct : ∀ s ∈ c.mark.hnt.m₀, SimConj (pieceValue (JacquetOrdinary.piece c s))
    (shapeBlock c.X.D.factors.F c.X.D.factors.E U.rep (lab s))
  reflected : ∀ s ∈ c.mark.hnt.m₀, SimConj
    (pieceValue ⟨_,reflect c.X.D.factors.lift (JacquetOrdinary.piece c s).2⟩)
    (shapeBlock c.X.D.factors.F c.X.D.factors.E U.rep (dlab s))

set_option maxHeartbeats 800000 in
/-- Construct the full model, deriving the two smaller standard parameter
conditions from data on the original row. -/
def modelA (rules : Rules.{u,g,r,i,o,w,t,v,k,a,l,h,f,q})
    (cancel : SimConjCancelStatement.{u,0}) (hL : BlockLambdaStatement.{u})
    (matchWeil : InitialWeilMatchStatement.{u,w}) (direct : DirectSumLStatement.{u})
    (ordinary : JacquetOrdinaryStatement.{u,g,max g r,i,o,w,t,v,k,a,l})
    {U : c.blocks.WeilFamily} (O : Original.{u,g,r,i,o,w,t,v,k,a,l} c U)
    (H : JacquetInduction.{u,g,r,i,o,w,t,v,k,a,l,h,f,q,j,z,s₁,s₂} c C T D τ C.m ((C.t-C.d)/2))
    (ha : C.CaseA) (hit : T.system.ascend C.ρ C.d D.occ ((C.t-C.d)/2) = some τ)
    (off : ∀ j, j ≤ (C.t-C.d)/2 → ∀ σ, T.system.ascend C.ρ C.d D.occ j = some σ →
      JacquetOccurrence.Outside T C.ρ σ) :
    JacquetModelA.{u,g,r,i,o,w,t,v,k,a,l,h,f,q,j,z,s₁,s₂} c C T D τ where
  y := H.y
  p := H.p
  Z := H.Z
  occ := H.occ
  A := H.A
  cat := H.cat
  N := H.N
  Q := H.Q
  δ := H.δ
  range := H.range
  realization := H.realization
  inputs := H.inputs
  line := H.line
  run := H.run
  action := H.action
  dual := H.dual
  outside := H.outside
  off := off
  packing := H.packing
  blocks := H.blocks
  swapped := H.swapped
  comp := comparison H rules
  basis := JacquetBasisA.ofFamily (C := C) U H.present O.infinitesimal H.source
  same := H.same
  temp := H.temp
  dim := rfl
  traces := fun j w => U.agrees j w 1
  presents := H.presents
  standard := by
    have crit := rules.criterion T.spectrum (fun σ b n _ _ => TableOcc.gen_sq T.L σ b n) T.top
    have act' : JacquetHead.Action H.Z.dual H.run.U := by rw [H.dual]; exact H.action
    let recov := JacquetOccurrence.Packing.recoveryA.{u,g,r,i,o,w,t,v,k,a,l,h,f,q,s₁,s₂}
      (D := D) (c := c) (C := C) (T := T) (Z := H.Z) (L := H.run) H.packing rules.proj crit
      H.action act' ha (by rw [H.occ]; exact hit) H.outside off
    have hm : 0 < C.m := Multiset.count_pos.mpr (C.mem C.d le_rfl C.dt rfl)
    have parts := (recov.recover C.hd hm c.mark.hnt.standard₀ H.Q.standard).2.1
    have sub : H.Q.m₀ ≤ c.mark.hnt.m₀ := by rw [parts]; exact Multiset.le_add_right _ _
    exact ⟨_,JacquetLambda.standardA direct ordinary (c := c) (A := H.A) (Q := H.Q) sub H.same
      H.temp U.rep O.tempered O.lab O.dlab (fun s hs => O.direct s (Multiset.mem_of_le sub hs))
        (fun s hs => O.reflected s (Multiset.mem_of_le sub hs))⟩
  infinitesimal := fun parts => JacquetLambda.infinitesimalA cancel hL matchWeil direct ordinary
    (c := c) (C := C) (A := H.A) (Q := H.Q)
    (JacquetBasisA.ofFamily (C := C) U H.present O.infinitesimal H.source) parts H.same H.temp

set_option maxHeartbeats 800000 in
/-- Construct the penultimate model at the actual predecessor using the
odd rule and the same Weil representatives as the original presentation. -/
def modelB (rules : Rules.{u,g,r,i,o,w,t,v,k,a,l,h,f,q}) (U : c.blocks.WeilFamily)
    (H : JacquetInduction.{u,g,r,i,o,w,t,v,k,a,l,h,f,q,j,z,s₁,s₂} c C T D τ (C.m-1) 0)
    (hb : C.CaseB) (prev : T.Previous) (hit : T.spectrum.prev C.ρ C.d D.occ = some τ)
    (off : JacquetOccurrence.Outside T C.ρ τ) :
    JacquetModelB.{u,g,max g r,i,o,w,t,v,k,a,l,h,f,q,j,z,max g r,s₁,s₂} c C T D τ where
  y := H.y
  p := H.p
  Z := H.Z
  occ := H.occ
  A := H.A
  cat := H.cat
  N := H.N
  Q := H.Q
  δ := H.δ
  range := H.range
  realization := H.realization
  inputs := H.inputs
  line := H.line
  recov := by
    have crit := rules.criterion T.spectrum (fun σ b n _ _ => TableOcc.gen_sq T.L σ b n) T.top
    have act' : JacquetHead.Action H.Z.dual H.run.U := by rw [H.dual]; exact H.action
    exact JacquetOccurrence.Packing.recoveryB.{u,g,r,i,o,w,t,v,k,a,l,h,f,q,s₁,s₂}
      (D := D) (c := c) (C := C) (T := T) (Z := H.Z) (L := H.run) H.packing rules.proj crit
      (rules.odd T.spectrum T.top prev) H.action act' hb (by rw [H.occ]; exact hit) H.outside
      (by rw [H.occ]; exact off)
  blocks := H.blocks
  swapped := H.swapped
  comp := comparison H rules
  ρ := U.rep
  deligne := U.trivial
  traces := fun j w => U.agrees j w 1
  onLine := JacquetBasisA.onLine (C := C) U H.source
  same := H.same
  temp := H.temp
  presents := H.present
  presents' := H.presents

end JacquetInduction
end Langlands.Endoscopy.CoTempered
