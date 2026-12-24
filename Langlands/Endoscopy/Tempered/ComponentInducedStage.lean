import Langlands.Endoscopy.Classification.ProperTempered
import Langlands.Endoscopy.Classification.SummandTrace
import Langlands.Endoscopy.Classification.LocalAubertTransfer
import Langlands.Endoscopy.Tempered.CommonStageStatement

/-! # Proper tempered presentations with a possible residual orthogonal plane -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u v w i g r o a

namespace InducedLabels
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    (R : D.Operators) {x : Key K} (q : B.Presentation x)

/-- Compare the two central alternatives only at a missing representative.
The analytic condition on the residual group uses its component criterion. -/
structure ComponentInductionInput (A : Presentations R q) : Prop where
  proper : 0 < q.t
  single : Subsingleton {j // B.C.goodType (B.P x).group (q.gl j)}
  disjoint : (A.counts q).Disjoint
  assigned : Assigned R q (A.counts q)
  shift : ((∀ j, ¬ B.C.goodType (B.P x).group (q.gl j)) ∧
      (∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b)) ∨
    ((B.P x).bad = 0 ∧ PacketTable.SemisimpleParameters K ∧ ExchangeRows D q)
  principal : PrincipalInduction R q
  bound : (B.group x).AbelianIndexTwo → x.G.degree ≤ 2
  tempered : (q.proper proper).PreservesComponent R.linear (R.model q)

variable {R q}

/-- With vanishing Arthur representative, the full induction traces and
packet traces on the connected test space give equivalent principal tests. -/
theorem principal_iff_of_split {N : q.Counts} (hp : B.Presents x) (ht : x.G.Tempered x.ψ)
    (S : R.Splitting q N) : PrincipalInduction R q ↔ D.ECR1 x := by
  have eq (t : B.S.ConnectedTest (B.P x).group) :
      B.S.connectedValue (B.P x) (B.packet x) t = (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ *
        ∑ j : (B.packet q.residual).Occ,
          let c := (B.packet q.residual).toSupport j
          Character.distribution (B.group x).haar (R.ind q c) (R.adm q c) t.val := by
    rw [ECR.Spectrum.connectedValue, ECR.Spectrum.distribution,
      PacketTable.sArthur_eq_zero hp ht, add_zero, ← Equiv.sum_comp N.matchOcc, Fintype.sum_sigma]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    let c := (B.packet q.residual).toSupport j
    have h := Summands.trace_scalar (B.group x) (S c) (R.adm q c)
      (fun b => (N.label c.val b).property) LinearMap.id (fun _ => 1)
      (fun _ y => (one_smul ℂ _).symm) t.val
    refine (Finset.sum_congr rfl fun b _ => ?_).trans h.symm
    rw [N.preserves, map_zero, AddChar.map_zero_eq_one]
    rfl
  constructor
  · intro h f t hm
    rw [eq]
    exact h f t hm
  · intro h f t hm
    rw [← eq]
    exact h f t hm

private theorem det_of_dim (hd : ∀ b, B.C.dim (B.C.dualConj b) = B.C.dim b)
    (hk : B.C.kind (B.P x).group = .evenO) : (B.P x).family.det (z _) = 0 := by
  rw [B.kind, B.group_eq] at hk
  have even : (x.G.degree : ZMod 2) = 0 := by
    generalize x.G = G at hk ⊢
    cases G <;> simp_all only [Index.kind, Index.degree, Nat.cast_mul, Nat.cast_ofNat,
      CharTwo.two_eq_zero, zero_mul, reduceCtorEq]
  have dual : B.C.dim ∘ B.C.dualConj = B.C.dim := funext hd
  rw [← B.degree, ECR.Catalog.dimension, ECR.Parameter.blocks, ECR.Catalog.expand,
    Multiset.map_add, Multiset.map_add, Multiset.map_map, Multiset.map_map, dual,
    Multiset.sum_add, Multiset.sum_add, Nat.cast_add, Nat.cast_add, add_right_comm,
    CharTwo.add_self_eq_zero, zero_add] at even
  change ((∑ j, B.C.dim ((B.P x).block j) : ℕ) : ZMod 2) = 0 at even
  simpa [GoodFamily.det, dimParity, ECR.Parameter.family, z] using even

theorem ComponentInductionInput.central {A : Presentations R q} (H : ComponentInductionInput R q A)
    (exchange : CentralExchangeStatement.{u,v,w,i,g,r,o,a}) (hp : ∀ y, B.Presents y) :
    (B.C.kind (B.P x).group = .evenO → (B.P x).family.det (z _) = 0) ∧
    CentralMatches D q := by
  rcases H.shift with ⟨bad, dim⟩ | ⟨hb, ss, he⟩
  · exact ⟨det_of_dim dim, fun _ hs => (hs fun j => (bad j.val j.property).elim).elim⟩
  · exact exchange D q ss hp hb he

end InducedLabels

open InducedLabels

/-- Both signed and common Whittaker rows use only these residual inputs. -/
def WordSupport (row : TablePlace.{u,v,w,i,g,r,o,a} → Prop → Prop) : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}) {restricted : Prop}, restricted → P.B.Paired P.p.residual →
    (P.B.packet P.p.residual).MultiplicityFree →
    (∀ b : Key P.K, b.G = P.p.residual.G → b.G.Smaller P.x.G → b.G.Tempered b.ψ → P.D.ECR2 b) →
    row P restricted → Supported P.R P.p P.z

variable {W : Type u} [Group W] [TopologicalSpace W]
    {L : LocalSystem.{u,v,w,i,g,r,o,a} W} {C : Comparisons W} {G : Index (Quadratic W)}
    {φ : G.Param} {q : (L.table G.extension).Presentation (G.key φ)}
    {A : Presentations (L.ops G.extension) q}

private theorem residual_facts (below : (L.componentClaims C).Below G)
    {K : Option (Quadratic W)} (b : Key K) (small : b.G.Smaller G) (ht : b.G.Tempered b.ψ) :
    (L.table K).Paired b ∧ ((L.table K).packet b).MultiplicityFree ∧ (L.transfer K).ECR2 b := by
  obtain ⟨H,rfl,ψ⟩ := b
  obtain ⟨rel,free,_⟩ := L.component_smaller below (H.key ψ) small ht
  exact ⟨rel.1.1, free, rel.1.2.2⟩

/-- The proper branch of the component tempered stage, with the ordinary
coefficient bounds at the target and the distinguished realization retained. -/
theorem componentInducedStage (single : SinglePairStatement.{u,v,w,i,g,r,o,a})
    (exchange : CentralExchangeStatement.{u,v,w,i,g,r,o,a})
    (below : (L.componentClaims C).Below G) (ht : G.Tempered φ)
    (H : ComponentInductionInput (L.ops G.extension) q A)
    (supported : ∀ z : q.Word, z.perm = 1 → Supported (L.ops G.extension) q z) :
    L.Relations G φ ∧ ((L.table G.extension).packet (G.key φ)).MultiplicityFree ∧
      (L.table G.extension).ComponentTemperedMembers (G.key φ) ∧
      (L.table G.extension).TemperedMembers (G.key φ) ∧
      (L.ops G.extension).Realizes q (A.counts q) := by
  let p := q.proper H.proper
  have hp := L.presents G.extension (G.key φ)
  have ht' := (p.tempered_factors hp (L.presents _ _) ht).1
  have hm := (residual_facts below q.residual p.smaller ht').2.1
  obtain ⟨det,central⟩ := H.central exchange (L.presents _)
  obtain ⟨paired,free,real,ecr,alir⟩ :=
    single _ q A hp ht H.proper H.single hm H.disjoint H.assigned det central supported
  have princ := (principal_iff_of_split (N := A.counts q) hp ht (A.split q)).mp H.principal
  have temp := L.proper_tempered below ht p (L.ops G.extension).linear ((L.ops G.extension).model q)
    H.tempered (N := A.counts q) real
  exact ⟨⟨⟨paired,princ,ecr⟩,alir⟩,free,
    ((L.table G.extension).componentMembers_iff_of_not_abelianIndexTwo _
      (p.not_abelian_index_two H.bound)).mpr temp,temp,real⟩

/-- Use the residual data at the exact place of each word. -/
theorem componentStageOfRows {row : TablePlace.{u,v,w,i,g,r,o,a} → Prop → Prop}
    (word : WordSupport row) (single : SinglePairStatement.{u,v,w,i,g,r,o,a})
    (exchange : CentralExchangeStatement.{u,v,w,i,g,r,o,a})
    (below : (L.componentClaims C).Below G) (restricted : C.restricted G) (ht : G.Tempered φ)
    (H : ComponentInductionInput (L.ops G.extension) q A)
    (rows : ∀ z : q.Word, z.perm = 1 → ∃ τ, row (wordPlace L G φ q z τ) (C.restricted G)) :
    L.Relations G φ ∧ ((L.table G.extension).packet (G.key φ)).MultiplicityFree ∧
      (L.table G.extension).ComponentTemperedMembers (G.key φ) ∧
      (L.table G.extension).TemperedMembers (G.key φ) ∧
      (L.ops G.extension).Realizes q (A.counts q) := by
  apply componentInducedStage single exchange below ht H
  intro z hz
  obtain ⟨τ,hτ⟩ := rows z hz
  let p := q.proper H.proper
  have ht' := (p.tempered_factors (L.presents _ _) (L.presents _ _) ht).1
  obtain ⟨hp,hf,_⟩ := residual_facts below q.residual p.smaller ht'
  exact word (wordPlace L G φ q z τ) restricted hp hf
    (fun b _ small temp => (residual_facts below b small temp).2.2) hτ

end Langlands.Endoscopy.Tempered
