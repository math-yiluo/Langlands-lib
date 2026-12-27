import Langlands.Endoscopy.CoTempered.ComponentOrderedSwap
import Langlands.Endoscopy.CoTempered.OrderedLeviProof
import Langlands.Endoscopy.CoTempered.SwapRealizationProof
import Langlands.Endoscopy.Tempered.ResidualActionProof
import Langlands.Endoscopy.Classification.LocalFactorsProof

/-! # The common field, the tempered fibers and the ordered Levi formulas -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet PacketCoordinates Tempered
open Langlands.Aubert.Twisted MeasureTheory PacketTable.Transfers
open scoped Classical
universe u t v k i g r o a l f b d s z j m n

namespace OrderedSwap
variable {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g r,o} K} {D : B.Transfers.{t,v,k,i,g,max g r,o,a}}
    {Λ : Type l} {S : StandardModules.{g,max g r,l} Λ}

private theorem dualDim (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} B S) (b : B.C.Block) :
    B.C.dim (B.C.dualConj b) = B.C.dim b := by
  have one : blockAction A.P.lift 1 = 1 := by
    cases A.P.lift <;> simp [blockAction]
  have h := A.C.dual b 1 1 1
  rw [one, inv_one, inv_one] at h
  change Matrix.trace ((A.C.rep (B.C.dualConj b)).val 1).val =
    Matrix.trace ((A.C.rep b).val 1).val at h
  simpa using h

/-- The two halves of the bad multiset have equal dimension. -/
private theorem detZero (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} B S)
    (x : Key K) (he : B.C.kind (B.P x).group = .evenO) :
    (B.P x).family.det (Packet.z (B.P x).I) = 0 := by
  have dual : B.C.dim ∘ B.C.dualConj = B.C.dim := funext (dualDim A)
  have degree : x.G.degree = B.C.dimension (B.P x).bad +
      (∑ j, (B.P x).family.dim j) + B.C.dimension (B.P x).bad := by
    rw [← B.degree x]
    simp only [ECR.Parameter.blocks, ECR.Catalog.expand, ECR.Catalog.dimension,
      Multiset.map_add, Multiset.sum_add, Multiset.map_map, dual]
    rfl
  rw [B.kind, B.group_eq] at he
  have even : (x.G.degree : ZMod 2) = 0 := by
    generalize x.G = H at he ⊢
    cases H <;> simp [Index.kind, Index.degree] at he ⊢
    exact Or.inl (by decide)
  rw [degree, Nat.cast_add, Nat.cast_add, Nat.cast_sum, add_right_comm,
    CharTwo.add_self_eq_zero, zero_add] at even
  simpa [Packet.GoodFamily.det, Packet.dimParity, Packet.z] using even

private theorem residualCo (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} B S)
    (hp : ∀ x, B.Presents x) {x : Key K} (co : x.G.CoTempered x.ψ) (p : B.Presentation x) :
    p.residual.G.CoTempered p.residual.ψ := by
  apply (B.coTempered_iff_blocks _ (hp _)).mpr
  intro b hb d
  have mem : b ∈ (B.P x).blocks := by
    rw [p.blocks]
    exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl hb)))
  have same (y : Key K) :
      (B.block y.G y.field_eq b).val ((1,d),1) = 1 ↔ (A.M.rep b).val ((1,d),1) = 1 := by
    obtain ⟨e, he⟩ := A.M.models.compare y.G y.field_eq b
    have eq := he 1 d 1
    rw [map_one] at eq
    have eid : e.conj LinearMap.id = LinearMap.id := by ext; simp
    have test (m : ComplexGL (B.C.dim b)) : m = 1 ↔ Matrix.toLin' m.val = LinearMap.id := by
      rw [← Matrix.toLin'_one, Matrix.toLin'.injective.eq_iff]
      exact ⟨by rintro rfl; rfl, fun h => Units.ext h⟩
    rw [test, test ((A.M.rep b).val ((1,d),1)), eq]
    exact ⟨fun h => (congrArg e.conj h).trans eid, fun h => e.conj.injective (h.trans eid.symm)⟩
  exact (same _).mpr ((same x).mp ((B.coTempered_iff_blocks x (hp x)).mp co b mem d))

private theorem blocks (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} B S)
    (C : PacketCoordinates B) (hp : ∀ x, B.Presents x) {x : Key K} (X : B.Swap x)
    (M : B.Models) (H : PacketTable.AubertFamily.OrderedData D A.M M X) : Nonempty X.Blocks := by
  have hg : GroundCompatible A.M.models := by
    intro y z u v
    rw [← A.P.base.injective.eq_iff, ← A.M.agrees y, ← A.M.agrees z, Subtype.val_inj]
  obtain ⟨σ, he, hc⟩ := H.exchange
  obtain ⟨_,_,_,e,eq,iso,dim⟩ := swapLabels x X.φ σ X.swapped (hp x) (hp X.original)
    (he x) ((starCatalog C A.M.models hg).2 x)
  exact ⟨⟨e,iso,dim,fun j => hc _ _ (eq j)⟩⟩

private theorem action (A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} B S)
    {I : Reflections B} {x : Key K} (ho : Outer B x) (hf : Fibers.{t,v,k,i,g,r,o,m,n} I x ho)
    (hr : (B.group x).haar.Regular) (hm : (B.packet x).MultiplicityFree) :
    ∃ d, Nonempty (B.Action x d) := by
  obtain ⟨bij,J,inst,C,inj,stable,fiber⟩ := hf
  refine (residualAction B x ho.1 (detZero A x ho.1) hr hm bij C (I x ho).character
    inj ?_ stable fiber).2.2.1
  intro y
  split
  · next hy => rw [(I x ho).character_of_mem hy, Units.val_one]
  · next hy => rw [(I x ho).character_of_not_mem hy, Units.val_neg, Units.val_one]

private theorem tempered (L : LocalSystem.{t,v,k,i,g,max g r,o,a} V)
    (G : Index (Quadratic V)) (ht : L.ComponentTemperedInput G)
    (x : Key K) (hx : x.G.degree ≤ G.degree) (temp : x.G.Tempered x.ψ) :
    (L.transfer K).ECR2 x ∧ ((L.table K).packet x).MultiplicityFree := by
  obtain ⟨H, e, ψ⟩ := x
  subst K
  have h := ht H hx ψ temp
  exact ⟨h.1.2.2, fun _ _ e => h.2.2.1.1 (Subtype.ext e)⟩

set_option maxHeartbeats 1800000 in
private theorem Parabolic.run {A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} B S}
    {I : Reflections B} {R : D.Operators} {x : Key K} {p : B.Presentation x}
    (T : Parabolic.{u,t,v,k,i,g,r,o,a,l,f,b,d} I A R p)
    (hi : OrderedImageStatement.{t,v,k,i,g,max g r,o,a})
    (hl : OrderedLiftingStatement.{t,v,k,i,g,max g r,o,a})
    (hb : B.TrivialEndpoint) (he : D.ECR2 p.residual)
    (row : (B.group p.residual).haar.Regular →
      OrderedLevi.Row.{t,v,k,i,g,r,o,s,j} B p.residual (shift I p.residual)) :
    ArthurPresentation.{u,t,v,k,i,g,max g r,o,a,l,f,b} A R p ∧
      ∀ s, Generic.ProductECR B (B.packet p.residual) (D.E p.residual s) := by
  let := T.F.countRes
  have reg : (B.group p.residual).haar.Regular :=
    Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  exact orderedLevi.{u,t,v,k,i,g,r,o,a,l,f,b,d,s,j} hi hl A R p hb he T.unpaired
    ⟨T.θ, T.T, T.F, T.involution, T.lift, _, row reg, T.Y, T.geometry, T.orbit⟩

variable {L : LocalSystem.{t,v,k,i,g,max g r,o,a} V} {G : Index (Quadratic V)}
    {U : PacketTable.AubertFamily.{t,v,k,i,g,max g r,o,s} (L.table G.extension) G.degree}
    {A : StarCommonField.{u,g,max g r,i,o,t,v,k,l} (L.table G.extension) S}
    {M : (L.table G.extension).Models} {I : Reflections (L.table G.extension)}
    (H : Data.{u,t,v,k,i,g,r,o,a,l,f,b,d,s,z,j,m,n} L G U A M I)
include H

private theorem temperedRow (ht : L.ComponentTemperedInput G) (x : Key G.extension)
    (hx : x.G.degree ≤ G.degree) (temp : x.G.Tempered x.ψ)
    (hr : ((L.table G.extension).group x).haar.Regular) :
    OrderedLevi.Row.{t,v,k,i,g,r,o,s,j} (L.table G.extension) x (shift I x) := by
  have hm := (tempered L G ht x hx temp).2
  refine ⟨fun h s => dite_eq_right h, Or.inl ⟨temp, hm, ?_⟩⟩
  intro ho
  obtain ⟨d, act⟩ := action A ho (H.fibers x hx temp ho) hr hm
  exact ⟨I x ho, d, act, fun s => dite_eq_left ho⟩

set_option maxHeartbeats 2000000 in
private theorem assignedRow (ht : L.ComponentTemperedInput G) (ha : U.Assigned)
    (C : PacketCoordinates (L.table G.extension)) (x : Key G.extension)
    (hx : x.G.degree ≤ G.degree) (co : x.G.CoTempered x.ψ)
    (hr : ((L.table G.extension).group x).haar.Regular) :
    OrderedLevi.Row.{t,v,k,i,g,r,o,s,j} (L.table G.extension) x (shift I x) := by
  let X := U.source x hx co
  have hm := (tempered L G ht X.swap.original hx X.swap.tempered).2
  have has : X.Assigned ((L.table G.extension).duality M) := by
    rw [← H.duality]
    exact ha x hx co
  refine ⟨fun h s => dite_eq_right h, Or.inr ⟨_, X, M, has, hm, ?_⟩⟩
  intro ho
  have he := X.swap.packetGroup_eq
  have old : Outer (L.table G.extension) X.swap.original :=
    ⟨by rw [he]; exact ho.1, ho.2⟩
  have reg : ((L.table G.extension).group X.swap.original).haar.Regular := by
    unfold PacketTable.group
    rw [he]
    exact hr
  obtain ⟨d, ⟨a⟩⟩ := action A old
    (H.fibers X.swap.original hx X.swap.tempered old) reg hm
  let T : SwapDeterminant.Data.{t,v,k,i,g,r,o,j} M X.swap :=
    ⟨I x ho, d, a, fun b => H.terminal x hx co ho d b (a.perm b) (a.label b)⟩
  exact ⟨blocks A C (L.presents _) X.swap M (H.rows x hx co), T, fun s => dite_eq_left ho⟩

set_option maxHeartbeats 2200000 in
private theorem assignedECR (ord : OrderedAubertStatement.{t,v,k,i,g,max g r,o,a,s})
    (ht : L.ComponentTemperedInput G) (ha : U.Assigned) (hs : U.Star) (hv : U.Virtual)
    (C : PacketCoordinates (L.table G.extension)) (x : Key G.extension)
    (hx : x.G.degree ≤ G.degree) (co : x.G.CoTempered x.ψ) :
    (L.transfer G.extension).ECR2 x := by
  let X := U.source x hx co
  have he := (tempered L G ht X.swap.original hx X.swap.tempered).1
  obtain ⟨cl, h⟩ := PacketTable.AubertFamily.endoscopic_of_ordered (L := L)
    ord starCatalog swapLabels A.M C U hx co M H.duality (H.rows x hx co) he
  exact (U.endoscopic_iff_ecr2 ha hs hv hx co cl).mp h

end OrderedSwap
open OrderedSwap

set_option maxHeartbeats 3500000 in
/-- Assemble the same operators with the ordered comparisons at all residual keys. -/
theorem componentOrderedSwap : ComponentOrderedSwapStatement.{u,t,v,k,i,g,r,o,a,l,f,b,d,s,z,j,m,n} := by
  intro ord hi hl V _ _ L G ht hb U ha hs hv C Λ S A M I H
  have op (x : Key G.extension) (hx : InRange G x) (p : (L.table G.extension).Presentation x) :
      ArthurPresentation.{u,t,v,k,i,g,max g r,o,a,l,f,b} A (L.ops G.extension) p ∧
      p.residual.G.CoTempered p.residual.ψ ∧
      ∀ s, Generic.ProductECR (L.table G.extension) ((L.table G.extension).packet p.residual)
        ((L.transfer G.extension).E p.residual s) := by
    have co := residualCo A (L.presents _) hx.2 p
    have le := (residualBound p).trans hx.bound
    obtain ⟨T⟩ := H.operators x hx p
    obtain ⟨hu, he⟩ := T.run hi hl hb (assignedECR H ord ht ha hs hv C _ le co)
      (assignedRow H ht ha C _ le co)
    exact ⟨hu, co, he⟩
  have real : SwapRealization.{u,t,v,k,i,g,r,o,a,s,z,l,f,b} L G U A M := by
    refine ⟨H.duality, H.rows, fun x hx p => (op x hx p).1, ?_⟩
    intro x hx p co X Y q eq h gl
    obtain ⟨ind, hq⟩ := H.pairs x hx p co q eq h gl
    refine ⟨ind, fun one => ?_⟩
    obtain ⟨T⟩ := hq one
    have temp : q.residual.G.Tempered q.residual.ψ := by
      rw [h]
      exact Y.swap.tempered
    have le := (residualBound q).trans hx.bound
    exact (T.run hi hl hb (tempered L G ht _ le temp).1
      (temperedRow H ht _ le temp)).1
  refine ⟨fun ψ co => assignedECR H ord ht ha hs hv C (G.key ψ) le_rfl co, ?_,
    fun x hx p => (op x hx p).2⟩
  refine ⟨A.ext, ?_, ?_, ?_, ?_, fun x hx p => (real.operators x hx p).signed, ?_⟩
  · intro Y e w
    obtain ⟨ψ,_⟩ := indexParameter Y
    exact A.M.agrees ⟨Y,e,ψ⟩ w
  · intro b w d a
    rw [← A.rep]
    exact A.C.dual b w d a
  · obtain ⟨ψ, temp, sw⟩ := indexParameter G
    have co : G.CoTempered ψ := ⟨ψ,temp,sw⟩
    obtain ⟨σ, ex, _⟩ := (H.rows (G.key ψ) le_rfl co).exchange
    have hσ := ((fieldComponent starCatalog A.M C (G.key ψ)).2 σ (ex _)).1
    exact fun b => ⟨σ b, hσ b⟩
  · intro σ hσ x hx co
    obtain ⟨τ, ex, comp⟩ := (H.rows x hx co).exchange
    exact (((fieldComponent starCatalog A.M C x).2 τ (ex x)).2 σ hσ).2 _ comp
  · intro σ hσ x hx p co X Y q eq h gl
    have blocks (j) : A.M.Swapped (p.gl (Fin.cast eq j)) (q.gl j) := by
      rw [gl j]
      exact hσ _
    obtain ⟨matchInd, op⟩ := real.pairs x hx p co q eq h blocks
    exact matchInd.comparison
      (Y.swap.old_simple (tempered L G ht Y.swap.original
        ((residualBound p).trans hx.bound) Y.swap.tempered).2)
      (fun one => (op one).signed)

end Langlands.Endoscopy.CoTempered
