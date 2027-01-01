import Langlands.Endoscopy.Classification.ProperFiniteChecks

/-! # Testing the packet in the table against a proper section -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet HarmonicAnalysis HarmonicAnalysis.HomogeneousFunctions.Renard
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2600000
universe u v w i g r o a e

namespace LocalGroup
open private CosetBasis.select from Langlands.Endoscopy.Classification.ComponentCosets

/-- Detect vanishing on the whole test space, with a single dimension bound
across all components. The sample can depend on the linear map. -/
theorem finite_cosets {H : LocalGroup.{g}} {E : Type e} [AddCommGroup E] [Module ℂ E]
    [FiniteDimensional ℂ E] (F : SchwartzBruhat H.X →ₗ[ℂ] E) (U : OpenSubgroup H.X) :
    ∃ L : OpenSubgroup H.X, L ≤ U ∧ IsCompact (L : Set H.X) ∧
      ∀ V : OpenSubgroup H.X, V ≤ L → ∀ hv : IsCompact (V : Set H.X),
        ∃ S : Finset H.X, S.card ≤ Module.finrank ℂ E ∧
          ((∀ f, F f = 0) ↔ ∀ a ∈ S, F (cosetTest V hv a) = 0) := by
  obtain ⟨n,b,_,hb⟩ := CosetBasis.select (F : SchwartzBruhat H.X → E)
  obtain ⟨L,hl,hc,hi⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance H.X
    (Finset.univ.image b) U
  refine ⟨L,hl,hc,?_⟩
  intro V hV hv
  let z : H.X → E := fun a => F (cosetTest V hv a)
  obtain ⟨m,a,ha,hs⟩ := CosetBasis.select z
  refine ⟨Finset.univ.image a,Finset.card_image_le.trans ?_,fun h a _ => h _,?_⟩
  · simpa only [Finset.card_univ] using ha.fintype_card_le_finrank
  intro h f
  have zero : Submodule.span ℂ (Set.range z) ≤ ⊥ := by
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact (Submodule.mem_bot ℂ).mpr (h _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
  have le : Submodule.span ℂ (Set.range (F : SchwartzBruhat H.X → E)) ≤ Submodule.span ℂ (Set.range z) := by
    rw [← hb]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    have hj := hi (b j) (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
    have hr : ∀ k : V, Hecke.TestFunction.rightTranslate (k : H.X) (b j) = b j :=
      fun k => Hecke.TestFunction.ext (hj.2 ⟨k,hV k.property⟩)
    obtain ⟨l,x,c,_,_,_,he⟩ := Hecke.RenardTestDecomposition.rightInvariantExpansion H.X V hv (b j) hr
    let : LocallyCompactSpace H.identity.toSubgroup := H.identity.isClosed.locallyCompactSpace
    change F (b j) ∈ _
    rw [expansion_eq H.identity.isClosed hv he,map_sum]
    apply Submodule.sum_mem
    intro k _
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x k,rfl⟩)
  exact (Submodule.mem_bot ℂ).mp (zero (le (Submodule.subset_span ⟨f,rfl⟩)))

end LocalGroup

namespace PacketTable.Transfers.Operators
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators} {q : B.Presentation x}
    {Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (max g r+1),o} B.S (B.P x)}

/-- Compare the assigned character sum with the word for each full class.
The difference is evaluated even outside the determinant support. -/
def assignmentDefect (R : D.Operators) (q : B.Presentation x) :
    SchwartzBruhat (B.group x).X →ₗ[ℂ] ((B.P x).family.Full → ℂ) :=
  LinearMap.pi fun b => (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ •
    (B.weightRow x (q.component (q.classWord b))).comp (B.characterValues x) -
      R.wordDistribution q (q.classWord b)

theorem assignmentDefect_apply (R : D.Operators) (q : B.Presentation x)
    (s : A (B.P x).I) (f : B.S.Test (B.P x).group) :
    R.assignmentDefect q f ((B.P x).family.centralRelations.mkQ (s + (B.P x).sArthur)) =
      B.S.distribution (B.P x) (B.packet x) s f - B.shiftedValues x (R.sectionValue q) s f := by
  simp only [assignmentDefect,LinearMap.pi_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    LinearMap.comp_apply,smul_eq_mul,wordDistribution_apply,weightRow,LinearMap.coe_mk,
    AddHom.coe_mk,sign,Presentation.classWord_spec,ECR.Spectrum.distribution]
  rfl

theorem assignmentDefect_iff : (∀ f, R.assignmentDefect q f = 0) ↔
    ∀ s f, B.S.distribution (B.P x) (B.packet x) s f = B.shiftedValues x (R.sectionValue q) s f := by
  constructor
  · intro h s f
    apply sub_eq_zero.mp
    rw [← assignmentDefect_apply,h,Pi.zero_apply]
  intro h f
  funext b
  obtain ⟨s,rfl⟩ := (B.P x).family.centralRelations.mkQ_surjective b
  have ha : (B.P x).sArthur + (B.P x).sArthur = 0 := funext fun _ => CharTwo.add_self_eq_zero _
  have he := R.assignmentDefect_apply q (s + (B.P x).sArthur) f
  rw [h,sub_self,add_assoc,ha,add_zero] at he
  exact he

theorem ProperModel.assign (M : R.ProperModel.{u,v,w,i,g,r,o,a} x Q) (hq : 0 < q.t)
    (h : ∀ f, R.assignmentDefect q f = 0) :
    R.ProperModel.{u,v,w,i,g,r,o,a} x (B.packet x) := by
  have e (s f) := (ProperModel.distribution.{u,v,w,i,g,r,o,a} M hq s f).trans
    ((assignmentDefect_iff.mp h) s f).symm
  obtain ⟨a,ha,ca⟩ := (packetDetermination B x Q (B.packet x)).1.mp e
  constructor
  · intro j
    obtain ⟨k,rfl⟩ := a.surjective j
    rw [ha]
    exact M.unitary k
  intro p hp
  obtain ⟨⟨N,d,hn,hd,⟨b,hb,cb⟩⟩,hv⟩ := M.compare p hp
  refine ⟨⟨N,d,hn,hd,b.trans a,fun j => (ha _).trans (hb j),
    fun j c => (ca _ c).trans (cb j c)⟩,fun z f => (e _ f).symm.trans (hv z f)⟩

theorem ProperPacket.assign (P : R.ProperPacket.{u,v,w,i,g,r,o,a} x (R.sectionValue q) Q)
    (hq : 0 < q.t) (h : ∀ f, R.assignmentDefect q f = 0) :
    R.ProperPacket.{u,v,w,i,g,r,o,a} x (R.sectionValue q) (B.packet x) := by
  have M : R.ProperModel.{u,v,w,i,g,r,o,a} x Q := ⟨P.unitary,P.compare⟩
  have N := ProperModel.assign.{u,v,w,i,g,r,o,a} M hq h
  have e (s f) := (ProperModel.distribution.{u,v,w,i,g,r,o,a} M hq s f).trans
    ((assignmentDefect_iff.mp h) s f).symm
  exact ⟨⟨fun s f _ => assignmentDefect_iff.mp h s f,
    fun he s f hf => (e s f).symm.trans (P.values.off he s f hf)⟩,N.unitary,
    fun f g m => (P.ecr1 f g m).trans (e 0 g.val),
    fun s f hf t ht => (P.ecr2 s f hf t ht).trans (e s f),N.compare⟩

/-- The same points test both section agreement and the assigned packet. -/
def AssignedChecks (R : D.Operators) (q : B.Presentation x) (V : OpenSubgroup (B.group x).X)
    (hv : IsCompact (V : Set (B.group x).X)) (S : Finset (B.group x).X) : Prop :=
  R.SectionChecks q V hv S ∧ ∀ a ∈ S, R.assignmentDefect q (cosetTest V hv a) = 0

/-- Common tests with the packet fixed in advance. -/
def AssignedCriterion (R : D.Operators) (q : B.Presentation x) : Prop :=
  ∀ U : OpenSubgroup (B.group x).X,
    ∃ L : OpenSubgroup (B.group x).X, L ≤ U ∧ L ≤ (B.group x).identity ∧
      IsCompact (L : Set (B.group x).X) ∧
      ∀ V : OpenSubgroup (B.group x).X, V ≤ L → ∀ hv : IsCompact (V : Set (B.group x).X),
        ∃ S : Finset (B.group x).X,
          S.card ≤ (Nat.card (B.Presentation x) + 1) * Nat.card (B.P x).family.Full ∧
          ∀ S' : Finset (B.group x).X, S ⊆ S' →
            (R.ProperModel.{u,v,w,i,g,r,o,a} x (B.packet x) ↔ R.AssignedChecks q V hv S') ∧
            ∀ C : ∀ s : {s // B.SimpleSides x s}, FlipBasis.{u,v,w,i,g,r,o,a} R q s.val,
              (R.ProperPacket.{u,v,w,i,g,r,o,a} x (R.sectionValue q) (B.packet x) ↔
                R.AssignedChecks q V hv S' ∧ ∀ s, (C s).Tests)

private theorem finite_assignment (R : D.Operators) (q : B.Presentation x) (U : OpenSubgroup (B.group x).X) :
    ∃ L : OpenSubgroup (B.group x).X, L ≤ U ∧ IsCompact (L : Set (B.group x).X) ∧
      ∀ V : OpenSubgroup (B.group x).X, V ≤ L → ∀ hv : IsCompact (V : Set (B.group x).X),
        ∃ S : Finset (B.group x).X, S.card ≤ Nat.card (B.P x).family.Full ∧
          ((∀ f, R.assignmentDefect q f = 0) ↔ ∀ a ∈ S, R.assignmentDefect q (cosetTest V hv a) = 0) := by
  have : Finite (B.P x).family.Full := Finite.of_surjective _ (Submodule.mkQ_surjective _)
  let _ := Fintype.ofFinite (B.P x).family.Full
  have h := LocalGroup.finite_cosets (H := B.group x)
    (E := (B.P x).family.Full → ℂ) (R.assignmentDefect q) U
  rw [Module.finrank_fintype_fun_eq_card,← Nat.card_eq_fintype_card] at h
  exact h

private theorem assigned_at (hq : 0 < q.t) (V : OpenSubgroup (B.group x).X)
    (hv : IsCompact (V : Set (B.group x).X)) (A : Finset (B.group x).X)
    (detect : R.AssignedChecks q V hv A → ∀ f, R.assignmentDefect q f = 0)
    (model : (∃ Q, R.ProperModel.{u,v,w,i,g,r,o,a} x Q) ↔ R.SectionChecks q V hv A)
    (packet : ∀ C : ∀ s : {s // B.SimpleSides x s}, FlipBasis.{u,v,w,i,g,r,o,a} R q s.val,
      (∃ Q, R.ProperPacket.{u,v,w,i,g,r,o,a} x (R.sectionValue q) Q) ↔
        R.SectionChecks q V hv A ∧ ∀ s, (C s).Tests) :
    (R.ProperModel.{u,v,w,i,g,r,o,a} x (B.packet x) ↔ R.AssignedChecks q V hv A) ∧
    ∀ C : ∀ s : {s // B.SimpleSides x s}, FlipBasis.{u,v,w,i,g,r,o,a} R q s.val,
      (R.ProperPacket.{u,v,w,i,g,r,o,a} x (R.sectionValue q) (B.packet x) ↔
        R.AssignedChecks q V hv A ∧ ∀ s, (C s).Tests) := by
  have zero (M : R.ProperModel.{u,v,w,i,g,r,o,a} x (B.packet x)) :=
    (assignmentDefect_iff.{u,v,w,i,g,r,o,a} (R := R) (q := q)).mpr (ProperModel.distribution.{u,v,w,i,g,r,o,a} M hq)
  constructor
  · constructor
    · exact fun M => ⟨model.mp ⟨_,M⟩,fun a _ => zero M (cosetTest V hv a)⟩
    · intro ha
      obtain ⟨_,M⟩ := model.mpr ha.1
      exact ProperModel.assign.{u,v,w,i,g,r,o,a} M hq (detect ha)
  intro C
  constructor
  · intro P
    obtain ⟨hc,hf⟩ := (packet C).mp ⟨_,P⟩
    exact ⟨⟨hc,fun a _ => zero ⟨P.unitary,P.compare⟩ (cosetTest V hv a)⟩,hf⟩
  · rintro ⟨ha,hf⟩
    obtain ⟨_,P⟩ := (packet C).mpr ⟨ha.1,hf⟩
    exact ProperPacket.assign.{u,v,w,i,g,r,o,a} P hq (detect ha)

theorem FiniteCriterion.assigned (H : R.FiniteCriterion.{u,v,w,i,g,r,o,a} q) (hq : 0 < q.t) :
    R.AssignedCriterion.{u,v,w,i,g,r,o,a} q := by
  intro U
  obtain ⟨L,hL,hi,_,h⟩ := H U
  obtain ⟨J,hJ,hc,h'⟩ := finite_assignment.{u,v,w,i,g,r,o,a} R q L
  refine ⟨J,hJ.trans hL,hJ.trans hi,hc,?_⟩
  intro V hV hv
  obtain ⟨S,hs,sec⟩ := h V (hV.trans hJ) hv
  obtain ⟨T,ht,test⟩ := h' V hV hv
  refine ⟨S ∪ T,?_,?_⟩
  · rw [add_mul,one_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add hs ht)
  intro A hA
  obtain ⟨hS,hT⟩ := Finset.union_subset_iff.mp hA
  exact assigned_at.{u,v,w,i,g,r,o,a} (R := R) hq V hv A
    (fun ha => test.mpr (fun a h => ha.2 a (hT h))) (sec A hS).1 (sec A hS).2

end PacketTable.Transfers.Operators
end Langlands.Endoscopy.Classification
