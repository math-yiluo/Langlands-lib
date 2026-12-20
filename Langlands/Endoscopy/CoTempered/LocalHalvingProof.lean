import Langlands.Endoscopy.CoTempered.LocalHalving
import Langlands.Endoscopy.CoTempered.OppositeEigenvaluesProof
import Langlands.Endoscopy.Packet.CharacterExtension

/-! # From one inclusion to the reflection relation on a local packet -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet
open scoped Classical

universe u v w i g r o a

private theorem map_zero_of_distinct {L : LocalGroup.{g}} {c d : LocalGroup.Irr.{g,r} L}
    (hne : c ≠ d) (f : (L.model c).representation.IntertwiningMap (L.model d).representation) :
    f = 0 := by
  obtain ⟨hc, ec⟩ := c.val.exists_eq.choose_spec
  obtain ⟨hd, ed⟩ := d.val.exists_eq.choose_spec
  have : (L.model c).representation.IsIrreducible := hc
  have : (L.model d).representation.IsIrreducible := hd
  refine (Representation.IsIrreducible.bijective_or_eq_zero f).resolve_left fun hf => hne ?_
  exact Subtype.ext (ec.symm.trans
    ((SmoothRep.irreducibleIsoClass_eq_of_equiv hc hd (f.ofBijective hf)).trans ed))

section Splitting
variable {L : LocalGroup.{g}} {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ L.X V} {J : Type*} [Fintype J] {label : J → LocalGroup.Irr.{g,r} L}
    (h : Function.Injective label) (S : Summands ρ (fun j => (L.model (label j)).representation))

include h

/-- Only the projection with the source label can contribute to the total. -/
private theorem mem_inclusion (b : J)
    (f : (L.model (label b)).representation.IntertwiningMap ρ) (y : L.model (label b)) :
    f y ∈ LinearMap.range (S.inc b).toLinearMap := by
  have ht := S.total (f y)
  rw [Finset.sum_eq_single b] at ht
  · exact ⟨S.proj b (f y), ht⟩
  · intro k _ hk
    have hz := map_zero_of_distinct (h.ne hk.symm) ((S.proj k).comp f)
    have he : S.proj k (f y) = 0 := DFunLike.congr_fun hz y
    rw [he, map_zero]
  · simp

private theorem scalar_on_maps (A : ρ.IntertwiningMap ρ) (b : J) (z : ℂ)
    (hb : ∀ y, A (S.inc b y) = z • S.inc b y)
    (f : (L.model (label b)).representation.IntertwiningMap ρ) (y : L.model (label b)) :
    A (f y) = z • f y := by
  obtain ⟨v, hv⟩ := mem_inclusion h S b f y
  rw [← hv]
  exact hb v

private theorem stable_range (A : ρ.IntertwiningMap ρ) (b : J) :
    ∀ x ∈ LinearMap.range (S.inc b).toLinearMap, A x ∈ LinearMap.range (S.inc b).toLinearMap := by
  rintro _ ⟨v, rfl⟩
  exact mem_inclusion h S b (A.comp (S.inc b)) v

/-- Compare the two summands, with the known action on the first range. -/
private theorem scalar_on_second (A : ρ.IntertwiningMap ρ) (b b' : J) (P : TwoSummands ρ)
    (e₀ : (P.part false).toSubmodule = LinearMap.range (S.inc b).toLinearMap)
    (e₁ : (P.part true).toSubmodule = LinearMap.range (S.inc b').toLinearMap)
    (C : AubertComparison P A) (z z' : ℂ) (hz : z' = -z)
    (hb : ∀ y, A (S.inc b y) = z • S.inc b y) :
    ∀ y, A (S.inc b' y) = z' • S.inc b' y := by
  have hstab : ∀ i x, x ∈ (P.part i).toSubmodule → A x ∈ (P.part i).toSubmodule := by
    intro i
    cases i
    · rw [e₀]
      exact stable_range h S A b
    · rw [e₁]
      exact stable_range h S A b'
  let _ := C.add
  let _ := C.modU
  have opp := oppositeEigenvalues P C.Q A C.R C.B C.transport C.scalar C.tempered
  have hex : ∃ c, OppositeActions P A C.scalar c := by
    rcases C.compare with ⟨c, hc⟩ | ⟨T, c, hc⟩
    · exact ⟨c, opp.1 c hc⟩
    · exact ⟨c false, (opp.2 T c hstab hc).2.2⟩
  obtain ⟨_, act⟩ := hex
  have h₀ : ActsBy (P.part false).toSubmodule A.toLinearMap z := by
    rw [e₀]
    rintro _ ⟨v, rfl⟩
    exact hb v
  have h₁ : ActsBy (P.part true).toSubmodule A.toLinearMap z' :=
    act.2.2 (fun i => if i then z' else z) hz false h₀ true
  rw [e₁] at h₁
  exact fun y => h₁ _ ⟨y, rfl⟩

end Splitting

private theorem label_injective {M G A C : Type*} [AddCommGroup A] [AddCommGroup C]
    {L : PairedPacket M A} {P : PairedPacket G C} (N : InductionData L P)
    (h : P.MultiplicityFree) (d : L.Occ) : Function.Injective (N.label (L.label d)) := by
  intro b b' he
  have eq : N.matchOcc ⟨d,b⟩ = N.matchOcc ⟨d,b'⟩ := h
    ((N.preserves ⟨d,b⟩).trans (he.trans (N.preserves ⟨d,b'⟩).symm))
  exact eq_of_heq (Sigma.mk.inj (N.matchOcc.injective eq)).2

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} (p : B.Presentation x) (N : p.Counts)
    (S : R.Splitting p N)

/-- Testing the chosen inclusions suffices for every word and every equivariant map. -/
theorem acts_iff_onSummand (hm : (B.packet x).MultiplicityFree) :
    R.Acts p N ↔ ∀ z j, R.OnSummand p N S z j := by
  constructor
  · exact fun h z j => h z j ((S ((B.packet p.residual).toSupport j.1)).inc j.2)
  · intro h z j c f y
    exact scalar_on_maps (L := B.group x) (ρ := R.ind p c) (label := N.label c.val)
      (label_injective N hm j.1) (S c) (R.selfMap p z c) j.2
      (B.sign x (N.matchOcc j) (p.component z)) (h z j) f y

private theorem gen_inserted (ht : p.t = 1)
    (j : {j // B.C.goodType (B.P x).group (p.gl j)}) (b : Bool) :
    (B.P x).family.gen (p.places (.inr (j,b))) =
      (B.P x).family.centralRelations.mkQ (p.component p.flipAll) := by
  have : Subsingleton (Fin p.t) := by rw [ht]; infer_instance
  let : Unique {j // B.C.goodType (B.P x).group (p.gl j)} :=
    uniqueOfSubsingleton j
  simp only [PacketTable.Presentation.component, PacketTable.Presentation.flipAll, map_zero,
    zero_add, one_smul, Fintype.sum_unique]
  apply (B.P x).family.gen_eq
  change (B.P x).block _ = (B.P x).block _
  rw [p.inserts, p.inserts, Subsingleton.elim j default]

/-- Distinct summands over one inducing occurrence have opposite character values
on the single reflection. This uses only the pairing and its restriction. -/
theorem oppositeReflectionSigns (ht : p.t = 1) (hp : B.Paired x)
    (hi : Function.Injective (B.packet x).pairing) (hr : R.Realizes p N)
    (d : (B.packet p.residual).Occ) {b b' : N.Summand ((B.packet p.residual).label d)}
    (hne : b ≠ b') :
    B.sign x (N.matchOcc ⟨d,b'⟩) (p.component p.flipAll) =
      -B.sign x (N.matchOcc ⟨d,b⟩) (p.component p.flipAll) := by
  have hdiff : B.sign x (N.matchOcc ⟨d,b⟩) (p.component p.flipAll) ≠
      B.sign x (N.matchOcc ⟨d,b'⟩) (p.component p.flipAll) := by
    intro he
    apply hne
    suffices h : N.matchOcc ⟨d,b⟩ = N.matchOcc ⟨d,b'⟩ from
      eq_of_heq (Sigma.mk.inj (N.matchOcc.injective h)).2
    apply hi
    apply (B.P x).family.addChar_ext
    intro k
    obtain ⟨l, rfl⟩ := p.places.surjective k
    rcases l with l | ⟨j, t⟩
    · have h := (hr.2 ⟨d,b⟩ (e l)).trans (hr.2 ⟨d,b'⟩ (e l)).symm
      rw [BlockProjection.pad_e] at h
      exact h
    · rw [gen_inserted p ht j t]
      exact he
  rcases hp.2 (N.matchOcc ⟨d,b⟩) (p.component p.flipAll) with h | h <;>
    rcases hp.2 (N.matchOcc ⟨d,b'⟩) (p.component p.flipAll) with h' | h'
  · exact (hdiff (h.trans h'.symm)).elim
  · rw [h, h']
  · rw [h, h', neg_neg]
  · exact (hdiff (h.trans h'.symm)).elim

/-- The all-map criterion and the one-summand reflection test on the normalized induction. -/
theorem localHalving : LocalHalvingStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B D R x p N S hm
  refine ⟨acts_iff_onSummand R p N S hm, ?_⟩
  intro ht hp hi hr hc hd j
  obtain ⟨d, b'⟩ := j
  obtain ⟨b, hb⟩ := hd d
  by_cases he : b = b'
  · subst b'
    exact hb
  let c := (B.packet p.residual).toSupport d
  obtain ⟨P, e₀, e₁, ⟨C⟩⟩ := hc c b b' he
  exact scalar_on_second (L := B.group x) (ρ := R.ind p c) (label := N.label c.val)
    (label_injective N hm d) (S c) (R.selfMap p p.flipAll c) b b' P e₀ e₁ C
    (B.sign x (N.matchOcc ⟨d,b⟩) (p.component p.flipAll))
    (B.sign x (N.matchOcc ⟨d,b'⟩) (p.component p.flipAll))
    (oppositeReflectionSigns R p N ht hp hi hr d he) hb

end Langlands.Endoscopy.CoTempered
