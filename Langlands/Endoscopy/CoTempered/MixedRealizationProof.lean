import Langlands.Endoscopy.CoTempered.MixedRealization
import Langlands.Endoscopy.CoTempered.MixedInductionProof
import Langlands.Endoscopy.Classification.SummandTrace
import Langlands.Endoscopy.Packet.InductionCountingProof

/-! # Realizing the mixed induction on a packet table -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet SmoothRep HarmonicAnalysis
open scoped Classical

universe u v w i g r o a z
namespace MixedRealization

section Finite
variable {X Y : Type*} {I J : Type*} [Fintype I] [Fintype J]

private theorem coefficient (f : I → X) (x : X) :
    (∑ i, Finsupp.single (f i) (1 : ℂ)) x = ((summands f).count x : ℂ) := by
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply, summands, Multiset.count_map,
    ← Finset.filter_val, ← Finset.card_def, eq_comm (a := x), Finset.sum_boole]

/-- Compare all multiplicities before forgetting the admissibility proofs. -/
private theorem compare_sums {T : Type*} (θ : X → T → ℂ) (hi : LinearIndependent ℂ θ)
    (forget : X → Y) (f : I → X) (g : J → X)
    (he : ∀ t, ∑ i, θ (f i) t = ∑ j, θ (g j) t) :
    summands (forget ∘ f) = summands (forget ∘ g) := by
  have hc : (∑ i, Finsupp.single (f i) (1 : ℂ)) = ∑ j, Finsupp.single (g j) (1 : ℂ) := by
    apply hi.finsuppLinearCombination_injective
    simp only [map_sum, Finsupp.linearCombination_single, one_smul]
    exact funext fun t => by simpa only [Finset.sum_apply] using he t
  have hm : summands f = summands g := by
    apply Multiset.ext.mpr
    intro x
    apply Nat.cast_injective (R := ℂ)
    rw [← coefficient, ← coefficient, hc]
  simpa only [summands, Multiset.map_map] using congrArg (Multiset.map forget) hm

variable {R : I → Type*} [∀ j, Fintype (R j)] (f : (Σ j, R j) → Y)

private theorem nodup (h : Function.Injective f) : (summands f).Nodup :=
  Multiset.Nodup.map h Finset.univ.nodup

private theorem one_row (h : Function.Injective f) (j : I) :
    summands (fun b => f ⟨j,b⟩) ≤ summands f := by
  have hn : Function.Injective (fun b => f ⟨j,b⟩) := fun _ _ he =>
    eq_of_heq (Sigma.mk.inj (h he)).2
  apply (Multiset.le_iff_subset (Multiset.Nodup.map hn Finset.univ.nodup)).mpr
  intro y hy
  obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hy
  exact Multiset.mem_map.mpr ⟨⟨j,b⟩, by simp, rfl⟩

/-- Entire rows over distinct occurrences occupy disjoint parts of the packet. -/
private theorem two_rows (h : Function.Injective f) {j k : I} (hne : j ≠ k) :
    summands (fun b => f ⟨j,b⟩) + summands (fun b => f ⟨k,b⟩) ≤ summands f := by
  have hj := one_row f h j
  have hk := one_row f h k
  have hd : Disjoint (summands (fun b => f ⟨j,b⟩)) (summands (fun b => f ⟨k,b⟩)) := by
    apply Multiset.disjoint_iff_ne.mpr
    intro y hy z hz e
    obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp hy
    obtain ⟨c, _, rfl⟩ := Multiset.mem_map.mp hz
    exact hne (congrArg Sigma.fst (h e))
  apply (Multiset.le_iff_subset (Multiset.nodup_add.mpr
    ⟨Multiset.nodup_of_le hj (nodup f h), Multiset.nodup_of_le hk (nodup f h), hd⟩)).mpr
  intro y hy
  exact (Multiset.mem_add.mp hy).elim (fun h => Multiset.subset_of_le hj h)
    (fun h => Multiset.subset_of_le hk h)

end Finite

section Split
variable {G : LocalGroup.{g}} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G.X V} {J : Type*} [Fintype J] {label : J → LocalGroup.Irr.{g,r} G}
    (S : Summands ρ (fun j => (G.model (label j)).representation))

include S

private theorem character_sum (hρ : IsAdmissible ρ) (f : SchwartzBruhat G.X) :
    Character.distribution G.haar ρ hρ f = ∑ j, G.theta (label j) f := by
  have hs := S.trace_scalar G hρ (fun j => (label j).property) LinearMap.id
    (fun _ => 1) (fun _ _ => (one_smul ℂ _).symm) f
  simp only [one_mul] at hs
  exact hs

/-- Lift all target vectors at once through the given surjection, then
project to each summand. The equivalence permits a change of index. -/
private theorem split_quotient {I K : Type*} [Fintype I] [Fintype K] (e : J ≃ K)
    (U : I → StandardModule.{g,r} G.X)
    (f : ∀ i, (U i).rep.representation.IntertwiningMap ρ)
    (hf : ∀ y, ∃ x : ∀ i, (U i).rep, ∑ i, f i (x i) = y) :
    SemisimpleQuotient U (fun k => (label (e.symm k)).val) := by
  refine ⟨fun k => ⟨G.model (label (e.symm k)),
      (label (e.symm k)).val.exists_eq.choose_spec.choose⟩,
    fun k => (label (e.symm k)).val.exists_eq.choose_spec.choose_spec,
    fun k i => (S.proj (e.symm k)).comp (f i), ?_⟩
  intro y
  obtain ⟨x, hx⟩ := hf (∑ k, S.inc (e.symm k) (y k))
  refine ⟨x, fun k => ?_⟩
  change ∑ i, S.proj (e.symm k) (f i (x i)) = y k
  rw [← map_sum, hx, map_sum, Fintype.sum_eq_single k, S.retract]
  exact fun j hj => S.orthogonal _ _ (e.symm.injective.ne hj.symm) _

end Split

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
  {R : D.Operators} {y t : Key K} (q : B.Presentation y) (N : q.Counts)
  {p : B.Presentation t} {L : p.Counts} {d : Key K} {Z : Type z} {M : MixedBlocks Z}
  {F : MixedHead.Family B p.residual q.residual}
  {T : MixedHead.Comparison p.residual q.residual d D M F} {V : MixedHead.Family B t y}
  (A : Data R q p L d M F T V)

/-- Attaching the admissibility witness leaves the summand indices unchanged. -/
private def mark (x : LocalGroup.Irr.{g,r} (B.group q.residual)) :
    N.Summand x ≃ (MixedAubert.counts q N).Summand x.val where
  toFun b := ⟨⟨x.property⟩,b⟩
  invFun b := b.2
  left_inv _ := rfl
  right_inv _ := rfl

private theorem transport (S : R.Splitting q N) (hi : B.Independent y) (c : q.Class)
    {J : Type*} [Fintype J] (g : J → LocalGroup.Irr.{g,r} (B.group y))
    (he : ∀ f, Character.distribution (B.group y).haar (R.ind q c) (R.adm q c) f =
      ∑ j, (B.group y).theta (g j) f) :
    summands ((MixedAubert.counts q N).label c.val.val) = summands (fun j => (g j).val) := by
  refine compare_sums (B.S.theta (B.P y).group) hi Subtype.val
    (N.label c.val ∘ (mark q N c.val).symm) g ?_
  intro f
  rw [← (mark q N c.val).sum_comp]
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  exact (character_sum (G := B.group y) (ρ := R.ind q c) (label := N.label c.val)
    (S c) (R.adm q c) f).symm.trans (he f)

/-- Choose one common multiset for the inductions of a fixed tempered
parameter. Both rows in the two-member estimate use the same presentation. -/
private theorem at_parameter (S : R.Splitting q N) (hi : B.Independent y)
    (φ : TemperedBlockMultiset Z) :
    ∃ m : Multiset (IrreducibleIsoClass.{0,g,r} ℂ (B.group y).X),
      m.Nodup ∧ (∀ x ∈ m, A.param x = some (M.extend φ)) ∧
      (∀ c : q.Class, A.param₀ c.val.val = some φ →
        summands ((MixedAubert.counts q N).label c.val.val) ≤ m) ∧
      ∀ c c' : q.Class, A.param₀ c.val.val = some φ → A.param₀ c'.val.val = some φ →
        c.val.val ≠ c'.val.val → summands ((MixedAubert.counts q N).label c.val.val) +
          summands ((MixedAubert.counts q N).label c'.val.val) ≤ m := by
  by_cases h : ∃ c : q.Class, A.param₀ c.val.val = some φ
  · obtain ⟨u, e, H, hr, ha, _, free, param, compare⟩ := A.tempered φ h
    let toY := MixedHead.identify (B := B) y u ha
    let f := fun a : H.Occ => (toY (H.label ((B.packet e.residual).label a.1) a.2)).val
    have eq (a : H.Occ) : f a = (toY ((B.packet u).label (H.matchOcc a))).val := by
      rw [H.preserves]
    have inj : Function.Injective f := by
      intro a b hab
      rw [eq, eq] at hab
      exact H.matchOcc.injective (free (toY.injective (Subtype.ext hab)))
    have rows (c : q.Class) (hc : A.param₀ c.val.val = some φ) :
        ∃ j, MixedHead.identify q.residual e.residual hr ((B.packet e.residual).label j) = c.val ∧
          summands ((MixedAubert.counts q N).label c.val.val) = summands (fun b => f ⟨j,b⟩) := by
      obtain ⟨j, hj, he⟩ := compare c hc
      exact ⟨j, hj, transport q N S hi c (fun b => toY (H.label ((B.packet e.residual).label j) b)) he⟩
    refine ⟨summands f, nodup f inj, ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
      rw [eq]
      exact param _
    · intro c hc
      obtain ⟨j, _, hj⟩ := rows c hc
      rw [hj]
      exact one_row f inj j
    · intro c c' hc hc' hne
      obtain ⟨j, hj, ej⟩ := rows c hc
      obtain ⟨k, hk, ek⟩ := rows c' hc'
      rw [ej, ek]
      apply two_rows f inj
      rintro rfl
      exact hne (congrArg Subtype.val (hj.symm.trans hk))
  · exact ⟨0, by simp, by simp, fun c hc => (h ⟨c,hc⟩).elim, fun c _ hc => (h ⟨c,hc⟩).elim⟩

private theorem tempered_bounds (S : R.Splitting q N) (hi : B.Independent y) :
    let P := MixedAubert.classes (G := B.group q.residual) (B.packet q.residual)
    Nonempty (TemperedBounds M (fun x φ => x ∈ P.Support ∧ A.param₀ x = some φ)
      (MixedAubert.counts q N).label) ∧
    ∀ x ∈ P.Support, ∀ φ, A.param₀ x = some φ →
      ∀ b, A.param ((MixedAubert.counts q N).label x b) = some (M.extend φ) := by
  intro P
  choose m hm using at_parameter q N A S hi
  constructor
  · refine ⟨⟨Function.extend M.extend m (fun _ => 0), ?_, ?_, ?_⟩⟩
    · intro x φ _
      rw [M.extend_injective.extend_apply]
      exact (hm φ).1
    · rintro _ φ ⟨⟨j, rfl⟩, hj⟩
      rw [M.extend_injective.extend_apply]
      exact (hm φ).2.2.1 ((B.packet q.residual).toSupport j) hj
    · rintro _ _ φ ⟨⟨j, rfl⟩, hj⟩ ⟨⟨k, rfl⟩, hk⟩ hne
      rw [M.extend_injective.extend_apply]
      exact (hm φ).2.2.2 ((B.packet q.residual).toSupport j) ((B.packet q.residual).toSupport k)
        hj hk hne
  · rintro _ ⟨j, rfl⟩ φ hj b
    apply (hm φ).2.1
    apply Multiset.subset_of_le ((hm φ).2.2.1 ((B.packet q.residual).toSupport j) hj)
    exact Multiset.mem_map.mpr ⟨b, Finset.mem_val.mpr (Finset.mem_univ _), rfl⟩

/-- Every composition factor is in the image of the admissible classes,
since the full character is obtained by mapping that domain. -/
private theorem other_factor (j : (B.packet p.residual).Occ)
    (x : IrreducibleIsoClass.{0,g,r} ℂ (B.group q.residual).X)
    (hx : (F.standard j).factors x ≠ 0) (hne : x ≠ (F.standard j).label) :
    A.param₀ x ≠ none := by
  have h : x ∈ Set.range (fun c : LocalGroup.Irr.{g,r} (B.group q.residual) => c.val) := by
    by_contra hn
    have hz := Finsupp.mapDomain_of_notMem_range (F.character ((B.packet p.residual).label j)) x hn
    rw [F.factors, Finsupp.mapRange_apply] at hz
    exact hx (Int.cast_eq_zero.mp hz)
  obtain ⟨c, rfl⟩ := h
  apply (A.detects₀ c).mpr
  exact F.other j c hx (fun hc => hne ((congrArg Subtype.val hc).trans (F.head j)))

private def innerBounds (M : MixedBlocks Z) (p : B.Presentation t) (L : p.Counts) :
    TemperedBounds M (fun _ φ => φ = M.base)
      (fun j b => L.matchOcc ⟨j,b⟩) where
  packet _ := summands L.matchOcc
  nodup _ _ _ := nodup _ L.matchOcc.injective
  one j _ _ := one_row _ L.matchOcc.injective j
  two _ _ _ _ _ hne := two_rows _ L.matchOcc.injective hne

private theorem ambient_injective (V : MixedHead.Family B t y) :
    Function.Injective (fun j => (V.standard j).label) := by
  intro j k h
  apply V.distinct
  exact Subtype.ext ((V.head j).trans (h.trans (V.head k).symm))

include A in
private theorem quotient_at (S : R.Splitting q N) (j : (B.packet p.residual).Occ)
    (hj : F.quotient j ∈ (B.packet q.residual).Support) :
    SemisimpleQuotient (fun b => V.standard (L.matchOcc ⟨j,b⟩))
      ((MixedAubert.counts q N).label (F.quotient j).val) := by
  let c : q.Class := ⟨F.quotient j, hj⟩
  obtain ⟨f, hf⟩ := A.surjection j c rfl
  exact split_quotient (G := B.group y) (ρ := R.ind q c) (label := N.label c.val)
    (S c) (mark q N c.val) (fun b => V.standard (L.matchOcc ⟨j,b⟩)) f hf

private theorem induction_conditions
    (H : MixedInputs.{z,g,r,g,r,i,i,i,o,o,o,o,o,o,o} M (MixedAubert.counts q N)) :
    N.MultiplicityFree ∧ N.Disjoint := by
  obtain ⟨_, _, free, disj⟩ := mixedInduction M (MixedAubert.counts q N) H
  have supp (c : LocalGroup.Irr.{g,r} (B.group q.residual)) (hc : c ∈ (B.packet q.residual).Support) :
      c.val ∈ (MixedAubert.classes (G := B.group q.residual) (B.packet q.residual)).Support := by
    obtain ⟨j, rfl⟩ := hc
    exact ⟨j, rfl⟩
  constructor
  · intro c hc b b' he
    apply (mark q N c).injective
    exact free c.val (supp c hc) (congrArg Subtype.val he)
  · intro c hc c' hc' hne b b' he
    exact disj c.val (supp c hc) c'.val (supp c' hc') (fun e => hne (Subtype.ext e))
      (mark q N c b) (mark q N c' b') (congrArg Subtype.val he)

end MixedRealization

open MixedRealization in
/-- The residual transfer, tempered comparisons and equivariant surjections
realize mixed induction and identify the heads over each residual quotient. -/
theorem mixedRealization : MixedRealizationStatement.{u,v,w,i,g,r,o,a,z} := by
  intro head W _ _ K B D R y t q N p L d Z M F T V A hd hp hr he _ hq hi
  obtain ⟨⟨sign, pairing, transfer⟩, heads⟩ :=
    head D p.residual q.residual d M F T hd hp hr he
  obtain ⟨S⟩ := hq.1
  obtain ⟨⟨bounds⟩, extension⟩ := tempered_bounds q N A S hi
  have occurs (j : (B.packet p.residual).Occ) : F.quotient j ∈ (B.packet q.residual).Support := by
    obtain ⟨k, hk, _⟩ := (heads j).2
    exact ⟨k, hk⟩
  let correction : PairedPacket.{_,i,o}
      (IrreducibleIsoClass.{0,g,r} ℂ (B.group q.residual).X) (Packet.A (B.P d).I) := {
    Occ := (B.packet d).Occ
    label := fun j => (MixedHead.identify q.residual d T.same ((B.packet d).label j)).val
    pairing := fun j => ((B.packet d).pairing j).compAddMonoidHom
      (B.P d).family.centralRelations.mkQ.toAddMonoidHom }
  have positive (j : (B.packet t).Occ) : A.param (V.standard j).label = none := by
    rw [← V.head]
    exact not_ne_iff.mp (fun h => V.positive j ((A.detects _).mp h))
  let H : MixedInputs.{z,g,r,g,r,i,i,i,o,o,o,o,o,o,o} M (MixedAubert.counts q N) := {
    param₀ := A.param₀
    param := A.param
    SigmaClass := (B.packet p.residual).Occ
    standard := F.standard
    other := other_factor q A
    C := Packet.A (B.P d).I
    correction := correction
    generator := T.generator
    sign := sign
    pairing := pairing
    diagonal := A.diagonal
    transfer := transfer
    tempered := bounds
    extendsParam := extension
    TempClass := (B.packet t).Occ
    Index := fun j => L.Summand ((B.packet p.residual).label j)
    inner := fun j b => L.matchOcc ⟨j,b⟩
    smaller := innerBounds M p L
    outer := fun j b => V.standard (L.matchOcc ⟨j,b⟩)
    positive := fun _ _ => positive _
    uniqueness := fun _ _ _ _ h => ambient_injective V h
    quotient := by
      intro j _ _
      rw [← F.head]
      exact quotient_at q N A S j (occurs j) }
  obtain ⟨free, disj⟩ := induction_conditions q N H
  have count := (Packet.Induction.counting N free disj).2.1
  refine ⟨⟨H⟩, fun j => ⟨(heads j).1, (heads j).2, fun b => ⟨?_, ?_⟩⟩⟩
  · exact (count _ _ ⟨occurs j, b, rfl⟩).trans (heads j).1
  · have inj : Function.Injective (fun l => (V.standard (L.matchOcc ⟨j,l⟩)).label) := by
      intro l l' e
      exact eq_of_heq (Sigma.mk.inj (L.matchOcc.injective (ambient_injective V e))).2
    obtain ⟨l, hl⟩ := ((quotient_at q N A S j (occurs j)).heads inj).1
      (mark q N (F.quotient j) b)
    exact ⟨l, Subtype.ext (hl.trans (V.head _).symm)⟩

end Langlands.Endoscopy.CoTempered
