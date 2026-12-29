import Langlands.Endoscopy.Classification.ReducedPresentations

/-! # A common marked packet for all positive presentations -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open CoTempered Packet SimultaneousTransfer Langlands.Weil.Local Langlands.LocalFactor CommonClosure ConductorExponent
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1900000
universe u v w i g r o a

namespace PacketTable.Transfers.Operators
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators} {p : B.Presentation x}

/-- Descent and a common marked distribution on every positive presentation,
before comparison with the assigned packet or transfer from endoscopic factors. -/
structure CommonMarking (U : R.MarkedModel p) : Prop where
  positive : 0 < p.t
  descent : ∀ q : B.Presentation x, 0 < q.t → R.Descent q
  word : ∀ q : B.Presentation x, 0 < q.t → ∀ (w : q.Word) f,
    R.value q w f = B.S.distribution (B.P x) U.packet (q.component w + (B.P x).sArthur) f

namespace CommonMarking
variable {U : R.MarkedModel p} {q : B.Presentation x}

theorem of_reduction (U : R.MarkedModel p) (hp : 0 < p.t) (d : R.Descent p)
    (A : ReductionOperators.{u,v,w,i,g,r,o,a} R x) (F : B.RefinementRange)
    (nt : ¬ x.G.Tempered x.ψ) (laws : ∀ q : B.Presentation x, R.ActionLaws q)
    (lower : ∀ y : Key K, y.G.Smaller x.G → R.ALIR y) : CommonMarking U := by
  have t (q : B.Presentation x) (hq : 0 < q.t) := A.lift F nt laws lower q p hq hp
  refine ⟨hp,fun q hq => (t q hq).descent d (laws q),?_⟩
  intro q hq w f
  rw [U.distribution]
  exact (t q hq).marked d w f

theorem value (h : CommonMarking U) (hq : 0 < q.t) (s : A (B.P x).I) (f) :
    R.markedValue q s f = B.S.distribution (B.P x) U.packet s f := by
  unfold markedValue
  rw [h.word q hq,U.distribution,U.distribution,U.models.markedValue]
  unfold ComponentAction.value
  have e : (B.P x).sArthur + (B.P x).sArthur = 0 := funext fun _ => CharTwo.add_self_eq_zero _
  simp only [add_assoc,e,add_zero,q.shiftedWord_class]

theorem independent (h : CommonMarking U) (hq : 0 < q.t) (V : R.MarkedModel q) :
    V.packet.Matches U.packet (Equiv.refl _) (AddEquiv.refl _) := by
  apply (packetDetermination B x V.packet U.packet).1.mp
  intro s f
  exact (V.distribution s f).trans (h.value hq s f)

theorem realizes (h : CommonMarking U) (hq : 0 < q.t) (L : R.Lists q) :
    ∃ V : R.MarkedModel q, V.marking.Restricts ∧
      V.packet.Matches U.packet (Equiv.refl _) (AddEquiv.refl _) := by
  obtain ⟨M,m,hm,rest,_⟩ := (h.descent q hq).markedPacket L
  exact ⟨⟨M,hm,m⟩,rest,h.independent hq _⟩

theorem assigned (h : CommonMarking U) (ha : U.Assigned) (hq : 0 < q.t) (V : R.MarkedModel q) :
    V.Assigned := by
  apply (packetDetermination B x V.packet (B.packet x)).1.mp
  intro s f
  exact ((V.distribution s f).trans (h.value hq s f)).trans
    ((packetDetermination B x U.packet (B.packet x)).1.mpr ha s f)

end CommonMarking
end PacketTable.Transfers.Operators

namespace LocalSystem
open PacketTable.Transfers.Operators
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {L : LocalSystem.{u,v,w,i,u,max u r,o,a} (localWeilGroup F)}
    {C : Comparisons (localWeilGroup F)} {G : Index (Quadratic (localWeilGroup F))}
    {ψ : G.Param}

theorem InductionCatalog.refinement {K : Option (Quadratic (localWeilGroup F))}
    (s : L.InductionCatalog F K) : (L.table K).RefinementRange := by
  have st := (InductionCatalog.consequences F L s).2.1
  obtain ⟨⟨A⟩,_,E,ρ,M,_,_,hc,_⟩ := s
  refine ⟨?_,L.presents K,st,M.good_fixed A,(M.dual_involutive A).injective⟩
  apply PacketTable.semisimpleParameters_of_weil E (base E)
  intro G hG
  let b : localWeilGroup E ≃* ↥(weilSubgroup E (base E)) :=
    { toFun := baseInclusion E
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  exact ⟨(M.weil G hG).trans b, (hc G hG).comp continuous_subtype_val⟩

theorem common_marking (below : (L.componentClaims C).Below G)
    (cat : L.InductionCatalog F G.extension) (nt : ¬ G.Tempered ψ)
    (ops : (L.ops G.extension).InductionOperators (G.key ψ))
    (A : (L.ops G.extension).ReductionOperators.{u,v,w,i,u,r,o,a} (G.key ψ))
    {q : (L.table G.extension).Presentation (G.key ψ)} (one : q.t = 1)
    (h : (L.ops G.extension).ReflectionScalars q) (U : (L.ops G.extension).MarkedModel q) :
    CommonMarking U := by
  have lower {K : Option (Quadratic (localWeilGroup F))} (y : Key K) (hy : y.G.Smaller G) :
      (L.ops K).ALIR y := by
    obtain ⟨J,rfl,φ⟩ := y
    obtain ⟨_,_,_,_,_,_,_,allJ,_⟩ := below J hy
    exact (allJ φ).2
  exact CommonMarking.of_reduction U (by omega) (h.descent one (ops.laws q)) A cat.refinement nt
    ops.laws lower

end LocalSystem
end Langlands.Endoscopy.Classification
