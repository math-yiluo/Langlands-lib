import Langlands.Endoscopy.CoTempered.MixedPlaneRows
import Langlands.Endoscopy.CoTempered.MixedScalarCoordinates
import Langlands.Endoscopy.CoTempered.JacquetFieldSteps

/-! # The unique selection and its negative product at the split plane -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedPlane
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind MixedScalar
open scoped Classical
universe u g r i o w t v k a l h y₁ z₁ f s₁
set_option maxHeartbeats 4400000

variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {Λ : Type l} {W : Type w} [DecidableEq W]

section
private theorem fiber_one {X G : Type*} [AddCommGroup G] (F : Packet.PairedPacket X G)
    (x : X) (h : F.multiplicity x = 1) : Subsingleton (F.Fiber x) :=
  Fintype.card_le_one_iff_subsingleton.mp h.le

variable {B : PacketTable.{t,v,k,i,g,r,o} K} {J : PacketTable.Transfers.{t,v,k,i,g,r,o,a} B}
    {R : J.Operators} {S : StandardModules.{g,r,l} Λ} {ok : StarPacketRange.{u,g,r,i,o,t,v,k,a,l} R S}
    {c : StarPacketCase.{u,g,r,i,o,w,t,v,k,a,l} R S W ok} {C : StarChain c.X.φ₀ c.X.p₀}
    {dual : W → W} {hρ : dual C.ρ = C.ρ} {hg : dual c.X.block = c.X.block}
    {x y z d : Key K}
    {I : MixedSelect.FamilyInput.{u,g,r,i,o,w,t,v,k,a,l,h} c C dual hρ hg x y z d}

/-- A unique base occurrence forces uniqueness of both inducing occurrences.
Only the two selected multiplicities are needed. -/
theorem uniqueSelection (single : Subsingleton (B.packet z).Occ)
    (p q : MixedSelect.FamilySelected I) : p = q := by
  have hj : p.j = q.j := single.elim _ _
  have hk : p.k' = q.k' := by
    have sub : Subsingleton ((B.packet y).Fiber (I.F.quotient p.j)) :=
      fiber_one (B.packet y) _ p.once
    exact congrArg Subtype.val (sub.elim ⟨p.k',p.head⟩ ⟨q.k',by rw [hj]; exact q.head⟩)
  have ho : p.occ = q.occ := by
    have sub : Subsingleton ((B.packet x).Fiber ((B.packet x).label p.occ)) :=
      fiber_one (B.packet x) _ p.once'
    exact congrArg Subtype.val (sub.elim ⟨p.occ,rfl⟩ ⟨q.occ,by rw [p.label,hj]; exact q.label⟩)
  cases p
  cases q
  simp only at hj hk ho
  subst_vars
  rfl
end

variable {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {S : StandardModules.{g,max g r,l} Λ}
    {ok : StarPacketRange.{u,g,max g r,i,o,t,v,k,a,l} (L.ops K) S}
    {c : StarPacketCase.{u,g,max g r,i,o,w,t,v,k,a,l} (L.ops K) S W ok}
    {C : StarChain c.X.φ₀ c.X.p₀} {A : Coordinates L c C}
    (P : MixedKeys.Pair c A.names (MixedShift.replacement c.X C id rfl rfl))
    (N : P.p.Counts) {H : P.q.Counts} {base z : Key K}
    (R : MixedPlane (L.ops K) P.p N P.q H base z (MixedShift.replacement c.X C id rfl rfl).blocks)
    (I : MixedSelect.FamilyInput.{u,g,max g r,i,o,w,t,v,k,a,l,h} c C id rfl rfl
      P.p.residual P.q.residual base R.d)

/-- One order of negative segments, with its product in the Jacquet tower. -/
structure SelectedOrder (U : c.blocks.WeilFamily) where
  sel : MixedSelect.FamilySelected I
  order : MixedSource.FamilyOrder.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁} sel A.b U.rep
  product : Product.{u,g,r,i,o,w,t,v,k,a,l,h,f} P N R I sel
    (@MixedSource.FamilyOrder.D.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁} V _ _ K (L.table K)
      (L.transfer K) Λ S (L.ops K) W _ ok c C id rfl rfl P.p.residual P.q.residual
      base R.d I sel A.b U.rep order)

variable {P N R I} {U : c.blocks.WeilFamily}

/-- Any Weil family of the same inducing labels gives the catalog trace
used in the smaller presentation. -/
theorem catalog_of_coordinates (P : MixedKeys.Pair c A.names (MixedShift.replacement c.X C id rfl rfl))
    (U : c.blocks.WeilFamily) (b : W) (hb : ∃ n, (b,n) ∈ c.X.φ₀) (l m : ℕ+) w (d a : SL₂) :
    Matrix.trace (((L.table K).block P.p.residual.G P.p.residual.field_eq (A.names.block (b,l,m))).val
      ((w,d),a)).val = Matrix.trace (arthurBlock (U.rep b) l m
        ((((c.T.field.atRank P.change.same).atRank P.p.same).move w,d),a)) := by
  rw [A.catalog P b hb]
  obtain ⟨j,rfl⟩ := Coordinates.occurs hb
  rw [trace_arthurBlock,trace_arthurBlock,A.traces,U.agrees]

/-- The ordinary coordinates, vanishing away from the table and this one
ordered product supply all the inducing data. -/
theorem SelectedOrder.source (O : SelectedOrder.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P N R I U)
    (range : StandardRange (L.table K)) (cat : BlockTraceCatalog (L.table K))
    (real : (L.ops K).Realizes P.p N)
    (existence : ExistenceInputs N S c.mark.ρ c.X.D.factors.a c.X.D.factors.b)
    (outside : JacquetOccurrence.Outside I.T C.ρ I.swap.occ) :
    Source.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P N R I A.b U where
  range := range
  cat := cat
  realizes := real
  existence := existence
  size := A.size
  label := A.H.line.source
  infinitesimal := A.H.infinitesimal
  catalog := catalog_of_coordinates P U
  outside := outside
  orders s := by
    have same := uniqueSelection R.single s O.sel
    subst s
    exact ⟨O.order,O.product⟩

/-- The vanishing hypothesis follows from transfer at the missing blocks
of the swapped occurrence. -/
theorem SelectedOrder.ofTransfer (O : SelectedOrder.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P N R I U)
    (range : StandardRange (L.table K)) (cat : BlockTraceCatalog (L.table K))
    (real : (L.ops K).Realizes P.p N)
    (existence : ExistenceInputs N S c.mark.ρ c.X.D.factors.a c.X.D.factors.b)
    (absent : TableJacquetData.AbsentTransfer.{t,v,k,i,g,max g r,o,w,s₁} I.T.L I.swap.occ I.T.jac) :
    Source.{u,g,r,i,o,w,t,v,k,a,l,h,y₁,z₁,f} P N R I A.b U :=
  O.source range cat real existence (JacquetOccurrence.outsideOfTransfer I.T I.swap.occ absent C.ρ)

end Langlands.Endoscopy.CoTempered.MixedPlane
