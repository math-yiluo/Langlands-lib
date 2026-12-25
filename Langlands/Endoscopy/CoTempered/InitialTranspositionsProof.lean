import Langlands.Endoscopy.CoTempered.InitialTranspositions
import Langlands.Endoscopy.CoTempered.MixedLinked
import Langlands.Representation.Classification.SegmentSocleProductComparison
import Langlands.Representation.Classification.SegmentHeadSupportLeftExact
import Langlands.Representation.Classification.LanglandsSubrepresentationProof
import Langlands.Representation.Classification.CuspidalIntegralTwistFreenessProof
import Langlands.Representation.Classification.SegmentIntervalLinkage

/-! # Constructing the transpositions from segment products -/

noncomputable section
set_option maxHeartbeats 1600000
namespace Langlands.Endoscopy.CoTempered
open _root_.CategoryTheory Langlands.Endoscopy.Classification ECR.NegativePacking
open Langlands.PadicField.TopologicalData Langlands.Classification.SegmentHeadSupport
open SmoothRep TwistedAubert.GLComplex

universe g r
namespace InitialTranspositions
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{g} p} {T : F.TopologicalData}
    {ρ : T.CuspidalDatum.{max g r,g}} {z i : ℕ} {n : ℕ}
    {G : LocalGroup.{g}} {X Y Z : SmoothRep.{0,g,max g r} ℂ G.X}

private theorem block_coord (ρ : T.CuspidalDatum.{max g r,g}) (z : ℕ) :
    (block ρ z).HasIntegralCoordinates ρ (-(z : ℤ)) 0 :=
  Segment.ofIntegralInterval_hasIntegralCoordinates _ _ _ _

private theorem point_coord (ρ : T.CuspidalDatum.{max g r,g}) (i : ℕ) :
    (point ρ i).HasIntegralCoordinates ρ (-(i : ℤ)-1) (-(i : ℤ)-1) :=
  Segment.ofIntegralInterval_hasIntegralCoordinates _ _ _ _

private theorem block_first : ¬ (block ρ z).Precedes (point ρ i) := by
  rw [(block_coord ρ z).precedes_iff (Langlands.Classification.cuspidalIntegralTwistFreeness F T)
    (point_coord ρ i)]
  unfold Segment.IntervalPrecedes
  omega

private theorem point_first : (point ρ i).Precedes (block ρ z) ↔ z = i := by
  rw [(point_coord ρ i).precedes_iff (Langlands.Classification.cuspidalIntegralTwistFreeness F T)
    (block_coord ρ z)]
  unfold Segment.IntervalPrecedes
  omega

private theorem replacement : (block ρ i).IsUnionIntersectionReplacement (point ρ i)
    (block ρ (i+1)) none := by
  have h := point_coord ρ i
  have k := block_coord ρ i
  constructor
  · rw [Set.union_comm]
    unfold block
    simp only [show (-((i+1 : ℕ) : ℤ)) = -(i : ℤ)-1 by omega]
    exact h.support_union_eq k (by omega) (by omega) (by omega)
  · change (block ρ i).support ∩ (point ρ i).support = ∅
    apply Set.eq_empty_of_forall_notMem
    rintro σ ⟨hσ,hσ'⟩
    obtain ⟨a,ha,_,ea⟩ := k.mem_support_iff.mp hσ
    obtain ⟨b,_,hb,eb⟩ := h.mem_support_iff.mp hσ'
    have hab := ρ.integralTwist_injective (Langlands.Classification.cuspidalIntegralTwistFreeness F T)
      (ea.trans eb.symm)
    omega

private theorem ordered {d : T.SegmentProductDatum.{max g r,g} n}
    {R : T.Segment.{max g r,g} → T.Segment.{max g r,g} → Prop} {Δ Γ : T.Segment.{max g r,g}}
    (hd : List.ofFn d.segments = [Δ,Γ]) (h : R Δ Γ) :
    ∀ j k, j < k → R (d.segments j) (d.segments k) := by
  have hp : (List.ofFn d.segments).Pairwise R := by simp [hd,h]
  exact fun _ _ hjk => List.pairwise_ofFn.mp hp hjk

private theorem nested_ordered {d : T.SegmentProductDatum.{max g r,g} n} {A : Multiset ℕ}
    (hd : d.multisegment = A.map (block ρ)) : d.IsPrecedenceOrdered := by
  have mem (j) : ∃ a, d.segments j = block ρ a := by
    have hm : d.segments j ∈ d.multisegment := Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j,rfl⟩)
    rw [hd] at hm
    obtain ⟨a,_,ha⟩ := Multiset.mem_map.mp hm
    exact ⟨a,ha.symm⟩
  intro j k _
  obtain ⟨a,ha⟩ := mem j
  obtain ⟨b,hb⟩ := mem k
  rw [ha,hb,(block_coord ρ a).precedes_iff (Langlands.Classification.cuspidalIntegralTwistFreeness F T)
    (block_coord ρ b)]
  unfold Segment.IntervalPrecedes
  omega

private theorem Products.commutes (P : Products X Y) (hd : letI := P.prime; P.d.IsPrecedenceOrdered)
    (he : letI := P.prime; P.e.IsPrecedenceOrdered)
    (hm : letI := P.prime; P.d.multisegment = P.e.multisegment) :
    Nonempty (X.representation.Equiv Y.representation) := by
  let := P.prime
  let := P.T.topology
  obtain ⟨e⟩ := Langlands.Classification.orderedSegmentHeadProductIndependence.{g,r}
    P.F P.T P.n P.d P.e hd he P.hd P.he hm
  exact ⟨(P.before.trans (equivOfIso (P.outer.mapIso e))).trans P.after⟩

private theorem Pair.same (P : Pair X Y z i) :
    letI := P.prime; P.d.multisegment = P.e.multisegment := by
  let := P.prime
  unfold SegmentProductDatum.multisegment
  rw [P.left,P.right]
  exact Multiset.coe_eq_coe.mpr (List.Perm.swap _ _ _)

private theorem Pair.direct (P : Pair X Y z i) : letI := P.prime; P.d.IsPrecedenceOrdered := by
  let := P.prime
  exact ordered (R := fun a b => ¬ a.Precedes b) P.left block_first

private theorem Pair.commutes (P : Pair X Y z i) (h : z ≠ i) :
    Nonempty (X.representation.Equiv Y.representation) := by
  let := P.prime
  exact P.toProducts.commutes P.direct
    (ordered (R := fun a b => ¬ a.Precedes b) P.right (mt point_first.mp h)) P.same

/-- After a change of model at the source and postcomposition by an injection,
the first term of a short exact sequence still identifies the kernel. -/
private theorem kernel {A B C : SmoothRep.{0,g,max g r} ℂ G.X}
    (before : X.representation.Equiv B.representation)
    (after : C.representation.IntertwiningMap Y.representation) (ha : Function.Injective after)
    (fused : A.representation.Equiv Z.representation)
    (j : A.representation.IntertwiningMap B.representation)
    (q : B.representation.IntertwiningMap C.representation) (hj : Function.Injective j)
    (he : LinearMap.range j.toLinearMap = LinearMap.ker q.toLinearMap) :
    ∃ u : X.representation.IntertwiningMap Y.representation,
      Nonempty (u.ker.toRepresentation.Equiv Z.representation) := by
  let u := after.comp (q.comp before.toIntertwiningMap)
  let f := before.symm.toIntertwiningMap.comp j
  have mem (a) : f a ∈ u.ker.toSubmodule := by
    have h : j a ∈ LinearMap.ker q.toLinearMap := he ▸ (show j a ∈ LinearMap.range j.toLinearMap from ⟨a,rfl⟩)
    change after (q (before (before.symm (j a)))) = 0
    rw [before.apply_symm_apply, show q (j a) = 0 from h, _root_.map_zero]
  let l := f.toLinearMap.codRestrict u.ker.toSubmodule mem
  have inj : Function.Injective l := by
    intro a b hab
    exact hj (before.symm.injective (congrArg Subtype.val hab))
  have sur : Function.Surjective l := by
    rintro ⟨x,hx⟩
    have h : before x ∈ LinearMap.range j.toLinearMap := by
      rw [he]
      change q (before x) = 0
      apply ha
      rw [_root_.map_zero]
      exact hx
    obtain ⟨a,ha'⟩ := h
    refine ⟨a,Subtype.ext ?_⟩
    change before.symm (j a) = x
    rw [show j a = before x from ha',before.symm_apply_apply]
  let e : A.representation.Equiv u.ker.toRepresentation :=
    Representation.Equiv.mk (LinearEquiv.ofBijective l ⟨inj,sur⟩) fun g => by
      apply LinearMap.ext
      intro a
      apply Subtype.ext
      exact f.isIntertwining _ _ g a
  exact ⟨u,⟨e.symm.trans fused⟩⟩

private theorem Linked.map (P : Linked X Y Z i) :
    ∃ u : X.representation.IntertwiningMap Y.representation,
      Nonempty (u.ker.toRepresentation.Equiv Z.representation) := by
  let := P.prime
  let := P.T.topology
  have h₂ : P.d.length = 2 := by simpa using congrArg List.length P.left
  obtain ⟨h₀,h₁⟩ := (P.d.ofFn_segments_eq_pair h₂ _ _).mp P.left
  have hp : (P.d.segments ⟨1,by omega⟩).Precedes (P.d.segments ⟨0,by omega⟩) := by
    rw [h₀,h₁]
    exact point_first.mpr rfl
  have hu : (P.d.segments ⟨0,by omega⟩).IsUnionIntersectionReplacement
      (P.d.segments ⟨1,by omega⟩) (block P.ρ (i+1)) none := by
    rw [h₀,h₁]
    exact replacement
  obtain ⟨π,hπ⟩ := Langlands.Classification.orderedMultisegmentHeadExistence.{g,r}
    P.F P.T P.n P.d P.toPair.direct P.hd
  obtain ⟨q,hq,_⟩ := hπ.2.2.2
  obtain ⟨s,_,_,_,_⟩ := InputSequence.linked.{g,r} (D := P.T) (Z := π) P.d P.c h₂ hp
    (block P.ρ (i+1)) none hu P.union P.hc hπ q hq
  have hr := ordered (R := fun a b => ¬ b.Precedes a) P.right block_first
  obtain ⟨j,hj⟩ := (Langlands.Classification.langlandsSubrepresentationRealization.{g,r}
    P.p P.F P.T P.n P.e P.he hr).1 π ⟨P.d,P.toPair.same,hπ⟩
  obtain ⟨hi,hk,_⟩ := P.exactOuter (ofHom s.i) (ofHom s.q) s.exact.1 s.exact.2.1 s.exact.2.2
  exact kernel P.before (P.after.toIntertwiningMap.comp (hom (P.outer.map j)))
    (P.after.injective.comp (P.exactOuter.map_injective j hj)) P.fused _ _ hi hk

end InitialTranspositions
open InitialTranspositions

theorem initialTranspositions : InitialTranspositionsStatement.{g,r} := by
  intro G D H
  constructor
  · intro A z t
    obtain ⟨P⟩ := H.nested A z t
    let := P.prime
    exact P.toProducts.commutes (nested_ordered P.left) (nested_ordered P.right)
      (P.left.trans P.right.symm)
  · intro A z i t h
    obtain ⟨P⟩ := H.pair A z i t h
    exact P.commutes h
  · intro A i t
    obtain ⟨P⟩ := H.linked A i t
    exact P.map

end Langlands.Endoscopy.CoTempered
