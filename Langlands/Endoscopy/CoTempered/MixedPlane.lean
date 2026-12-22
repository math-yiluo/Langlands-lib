import Langlands.Endoscopy.CoTempered.MixedTemperedRows
import Langlands.Endoscopy.CoTempered.MixedAubertProof
import Langlands.Endoscopy.CoTempered.MixedHeadProof
import Langlands.Endoscopy.CoTempered.StarPacketC
import Langlands.Endoscopy.Classification.ActsOfALIRProof

/-! # Mixed induction over a singleton base packet -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet SmoothRep MixedRealization
open PacketTable.Transfers.Operators Parameter
open scoped Classical
universe u v w i g r o a z
set_option maxHeartbeats 1200000
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
  {x y : Key K} {Z : Type z}

/-- The entire packet at `t` indexes the source of the quotient map for the
unique base occurrence. In particular no presentation of `t` is required. -/
structure MixedPlane (R : D.Operators) (p : B.Presentation x) (N : p.Counts)
    (q : B.Presentation y) (H : q.Counts) (base t : Key K) (M : MixedBlocks Z) where
  single : Subsingleton (B.packet base).Occ
  group : y.G = x.G
  J : MixedAubert.Comparison p N q H
  F : MixedHead.Family B base q.residual
  V : MixedHead.Family B t y
  d : Key K
  e : Key K
  groupD : d.G = q.residual.G
  groupE : e.G = y.G
  T : MixedHead.Comparison base q.residual d D M F
  U : MixedHead.Comparison t y e D { M with base := M.extend M.base } V
  tempD : B.TemperedMembers d
  tempE : B.TemperedMembers e
  dual : R.Realizes q H
  order : MixedFiniteAction.{u,v,w,i,g,r,o,a} R p
  param₀ : IrreducibleIsoClass.{0,g,r} ℂ (B.group q.residual).X → Option (TemperedBlockMultiset Z)
  param : IrreducibleIsoClass.{0,g,r} ℂ (B.group y).X → Option (TemperedBlockMultiset Z)
  detects₀ : ∀ π : LocalGroup.Irr.{g,r} (B.group q.residual),
    (B.group q.residual).Tempered π → param₀ π.val ≠ none
  detects : ∀ π : LocalGroup.Irr.{g,r} (B.group y), param π.val ≠ none → (B.group y).Tempered π
  diagonal : ∀ j, param₀ (MixedHead.identify q.residual d T.same ((B.packet d).label j)).val =
    some M.diagonal
  tempered : TemperedInduction R q M param₀ param
  surjection : ∀ (j : (B.packet base).Occ) (c : q.Class), c.val = F.quotient j →
    ∃ f : ∀ b, (V.standard b).rep.representation.IntertwiningMap (R.ind q c),
      ∀ y, ∃ x : ∀ b, (V.standard b).rep, ∑ b, f b (x b) = y

namespace MixedPlane
variable {R : D.Operators} {p : B.Presentation x} {N : p.Counts} {q : B.Presentation y}
  {H : q.Counts} {base t : Key K} {M : MixedBlocks Z} (A : MixedPlane R p N q H base t M)

/-- The semisimple quotient in the induction data, obtained by projecting the
jointly surjective maps to the summands of the actual induction. -/
theorem quotient (j : (B.packet base).Occ) (hj : A.F.quotient j ∈ (B.packet q.residual).Support) :
    SemisimpleQuotient A.V.standard ((MixedAubert.counts q H).label (A.F.quotient j).val) := by
  let c : q.Class := ⟨A.F.quotient j, hj⟩
  let e := admissibleIndex q H c.val
  let label := H.label c.val ∘ e.symm
  obtain ⟨S⟩ := A.dual.1
  obtain ⟨f, hf⟩ := A.surjection j c rfl
  refine ⟨fun k => ⟨(B.group y).model (label k), (label k).val.exists_eq.choose_spec.choose⟩,
    fun k => (label k).val.exists_eq.choose_spec.choose_spec,
    fun k i => ((S c).proj (e.symm k)).comp (f i), ?_⟩
  intro v
  obtain ⟨u, hu⟩ := hf (∑ k, (S c).inc (e.symm k) (v k))
  refine ⟨u, fun k => ?_⟩
  change ∑ i, (S c).proj (e.symm k) (f i (u i)) = v k
  rw [← map_sum, hu, map_sum, Fintype.sum_eq_single k, (S c).retract]
  exact fun l hl => (S c).orthogonal _ _ (e.symm.injective.ne hl.symm) _

theorem injective : Function.Injective (fun j => (A.V.standard j).label) := by
  intro j k h
  exact A.V.distinct (Subtype.ext ((A.V.head j).trans (h.trans (A.V.head k).symm)))

private theorem other (j : (B.packet base).Occ)
    (b : IrreducibleIsoClass.{0,g,r} ℂ (B.group q.residual).X)
    (hb : (A.F.standard j).factors b ≠ 0) (hn : b ≠ (A.F.standard j).label) :
    A.param₀ b ≠ none := by
  have hr : b ∈ Set.range (fun c : LocalGroup.Irr.{g,r} (B.group q.residual) => c.val) := by
    by_contra h
    have he := Finsupp.mapDomain_of_notMem_range (A.F.character ((B.packet base).label j)) b h
    rw [A.F.factors, Finsupp.mapRange_apply] at he
    exact hb (Int.cast_eq_zero.mp he)
  obtain ⟨c, rfl⟩ := hr
  exact A.detects₀ c (A.F.other j c hb (fun h => hn ((congrArg Subtype.val h).trans (A.F.head j))))

private def innerBounds (hs : Subsingleton (B.packet base).Occ) (t : Key K) (M : MixedBlocks Z) :
    TemperedBounds M (fun _ : (B.packet base).Occ => fun φ => φ = M.base)
      (fun _ => id (α := (B.packet t).Occ)) where
  packet _ := summands id
  nodup _ _ _ := Multiset.Nodup.map Function.injective_id Finset.univ.nodup
  one _ _ _ := le_rfl
  two x y _ _ _ hne := (hne (hs.elim x y)).elim

include A in
theorem degree : y.G.degree ≤ x.G.degree := le_of_eq (congrArg Index.degree A.group)

include A in
/-- Build the mixed induction data with the same inner packet for the sole
base row. Only the forward residual and reverse ambient detection tests enter. -/
theorem inputs (facts : StarMixedFacts R x) :
    Nonempty (MixedInputs.{z,g,r,g,r,i,i,i,o,o,o,o,o,o,o} M (MixedAubert.counts q H)) := by
  have hq : q.residual.G.degree ≤ x.G.degree := by have := q.balance; have := A.degree; omega
  obtain ⟨⟨sign, pairing, transfer⟩, heads⟩ := mixedHead D base q.residual A.d M A.F A.T A.tempD
    (facts A.d (by rw [A.groupD]; exact hq)).1 (facts _ hq).2.1 (facts _ hq).2.2.1
  obtain ⟨S⟩ := A.dual.1
  obtain ⟨⟨bounds⟩, extension⟩ := A.tempered.bounds H S (facts _ A.degree).2.1
  let correction : PairedPacket.{_,i,o}
      (IrreducibleIsoClass.{0,g,r} ℂ (B.group q.residual).X) (Packet.A (B.P A.d).I) := {
    Occ := (B.packet A.d).Occ
    label := fun j => (MixedHead.identify q.residual A.d A.T.same ((B.packet A.d).label j)).val
    pairing := fun j => ((B.packet A.d).pairing j).compAddMonoidHom
      (B.P A.d).family.centralRelations.mkQ.toAddMonoidHom }
  exact ⟨{
    param₀ := A.param₀, param := A.param, SigmaClass := (B.packet base).Occ
    standard := A.F.standard, other := A.other
    C := Packet.A (B.P A.d).I, correction := correction, generator := A.T.generator
    sign := sign, pairing := pairing, diagonal := A.diagonal, transfer := transfer
    tempered := bounds, extendsParam := extension
    TempClass := (B.packet t).Occ, Index := fun _ => (B.packet t).Occ
    inner := fun _ => id, smaller := innerBounds A.single t M
    outer := fun _ => A.V.standard
    positive := by
      intro _ b
      rw [← A.V.head]
      exact not_ne_iff.mp (fun h => A.V.positive b (A.detects _ h))
    uniqueness := fun _ _ _ _ h => A.injective h
    quotient := by
      intro j _ _
      rw [← A.F.head]
      obtain ⟨k, hk, _⟩ := (heads j).2
      exact A.quotient j ⟨k,hk⟩ }⟩

/-- The intertwining action on the smaller presentation, with the dual of each
marked constituent over a residual head identified at an inner occurrence. -/
theorem action (real : R.Realizes p N) (facts : StarMixedFacts R x) :
    R.Acts p N ∧ N.MultiplicityFree ∧ N.Disjoint ∧
    ∀ (j : N.Occ) (i : (B.packet base).Occ),
      A.J.residual ((B.packet p.residual).label j.1) = A.F.quotient i →
      ∃ (k : (B.packet y).Occ) (l : (B.packet t).Occ),
        (B.packet y).label k = A.J.ambient ((B.packet x).label (N.matchOcc j)) ∧
        (B.packet y).multiplicity ((B.packet y).label k) = 1 ∧
        (B.packet y).label k = A.V.quotient l ∧
        ∀ s, B.sign y k s = B.sign t l (A.U.erase s) := by
  obtain ⟨inputs⟩ := A.inputs facts
  obtain ⟨-, hi, hecr, -⟩ := facts y A.degree
  obtain ⟨-, -, free, disj, eq⟩ := mixedAubert p N q H M inputs A.J hi
  obtain ⟨Y, _, _, word, rep⟩ := A.order
  obtain ⟨pair, ind, ecr, alir⟩ := facts x le_rfl
  refine ⟨actsOfALIR R p N real free disj pair ind ecr alir (finiteActionOrder R p word rep),
    free, disj, ?_⟩
  intro j i hj
  let c := (B.packet p.residual).toSupport j.1
  have mem : A.J.ambient ((B.packet x).label (N.matchOcc j)) ∈ summands (H.label (A.F.quotient i)) := by
    rw [← hj, N.preserves]
    change _ ∈ summands (H.label (A.J.residual c.val))
    rw [← eq c]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ _)
  obtain ⟨b, -, hb⟩ := Multiset.mem_map.mp mem
  have hs : A.F.quotient i ∈ (B.packet q.residual).Support := by
    rw [← hj]
    exact A.J.support c.val c.property
  obtain ⟨l, hl⟩ := ((A.quotient i hs).heads A.injective).1 (admissibleIndex q H (A.F.quotient i) b)
  have head := (mixedHead D t y A.e { M with base := M.extend M.base } A.V A.U A.tempE
    (facts A.e (by rw [A.groupE]; exact A.degree)).1 hi hecr).2 l
  obtain ⟨k, hk, hsign⟩ := head.2
  refine ⟨k,l,?_,by rw [hk]; exact head.1,hk,hsign⟩
  exact hk.trans ((Subtype.ext ((A.V.head l).trans hl.symm)).trans hb)

end MixedPlane
end Langlands.Endoscopy.CoTempered
