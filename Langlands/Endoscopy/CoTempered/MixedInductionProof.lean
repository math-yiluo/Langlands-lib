import Langlands.Endoscopy.CoTempered.MixedInduction

/-! # Multiplicity and separation for the mixed residual parameter -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.CoTempered
open Packet SmoothRep Langlands.Classification

universe w g₀ v₀ g v a b c l p k s t i d

section Quotient
variable {G : Type g} [Group G] [TopologicalSpace G]
  {I : Type i} [Fintype I] {J : Type k} [Fintype J]
  {U : I → StandardModule.{g,v} G} {q : J → IrreducibleIsoClass.{0,g,v} ℂ G}

private theorem nonzero_vector (V : IrreducibleObject.{0,g,v} ℂ G) :
    ∃ v : V.val, v ≠ 0 := by
  let _ : V.val.representation.IsIrreducible := V.property
  let _ : Nontrivial V.val := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G)
    V.val.representation.asModule
  exact exists_ne 0

/-- Any nonzero entry in a quotient matrix detects the head class of its
column and has precisely the canonical head kernel. -/
private theorem entry (S : StandardModule.{g,v} G) (V : IrreducibleObject.{0,g,v} ℂ G)
    (f : S.rep.representation.IntertwiningMap V.val.representation) (hf : f ≠ 0) :
    irreducibleIsoClass V.val V.property = S.label ∧
    (headKernel S.rep.representation).toSubmodule = f.toLinearMap.ker := by
  let _ : V.val.representation.IsIrreducible := V.property
  have hs := (Representation.IsIrreducible.surjective_or_eq_zero f).resolve_right hf
  have hk := S.simpleHead.headKernel_eq _ V.property f hs
  obtain ⟨e⟩ := S.simpleHead.nonempty_headEquiv
  exact ⟨irreducibleIsoClass_eq_of_equiv V.property S.simpleHead.1
    ((headEquivOfSurjective f hs hk).symm.trans e), hk⟩

/-- A semisimple quotient of a sum of modules with pairwise distinct simple
heads uses only these heads, each at most once. -/
theorem SemisimpleQuotient.heads (h : SemisimpleQuotient U q)
    (hu : Function.Injective (fun i => (U i).label)) :
    (∀ j, ∃ i, q j = (U i).label) ∧ Function.Injective q := by
  obtain ⟨V, hv, f, hf⟩ := h
  have label (j : J) (i : I) (hn : f j i ≠ 0) : q j = (U i).label :=
    (hv j).symm.trans (entry _ _ _ hn).1
  have row (j : J) : ∃ i, f j i ≠ 0 := by
    obtain ⟨v, hn⟩ := nonzero_vector (V j)
    obtain ⟨x, hx⟩ := hf (Pi.single j v)
    by_contra! hz
    apply hn
    simpa [hz] using (hx j).symm
  have only (j : J) (i : I) (hn : f j i ≠ 0) (x : ∀ i, (U i).rep) :
      ∑ a, f j a (x a) = f j i (x i) := by
    apply Fintype.sum_eq_single i
    intro a ha
    have hz : f j a = 0 := by
      by_contra hne
      exact ha (hu ((label j a hne).symm.trans (label j i hn)))
    simp [hz]
  constructor
  · intro j
    obtain ⟨i, hi⟩ := row j
    exact ⟨i, label j i hi⟩
  intro j k hjk
  by_contra hne
  obtain ⟨i, hi⟩ := row j
  obtain ⟨a, ha⟩ := row k
  have hia : i = a := hu ((label j i hi).symm.trans (hjk.trans (label k a ha)))
  subst a
  obtain ⟨v, hn⟩ := nonzero_vector (V j)
  obtain ⟨x, hx⟩ := hf (Pi.single j v)
  have hz : f k i (x i) = 0 := by
    rw [← only k i ha, hx, Pi.single_eq_of_ne (Ne.symm hne)]
  have he : f j i (x i) = v := by rw [← only j i hi, hx, Pi.single_eq_same]
  apply hn
  rw [← he]
  change x i ∈ (f j i).toLinearMap.ker
  rw [← (entry _ _ _ hi).2, (entry _ _ _ ha).2]
  exact hz

end Quotient

section Tempered
variable {W : Type w} {B : MixedBlocks W}
  {X Y : Type*} {atParam : X → TemperedBlockMultiset W → Prop}
  {R : X → Type i} [∀ x, Fintype (R x)] {q : ∀ x, R x → Y}

/-- Cancel first the conjugate dual, then the original GL block. -/
theorem MixedBlocks.extend_injective (B : MixedBlocks W) : Function.Injective B.extend := by
  intro φ φ' h
  unfold extend at h
  exact add_left_cancel (add_right_cancel h)

theorem TemperedBounds.injective (H : TemperedBounds B atParam q)
    {x : X} {φ : TemperedBlockMultiset W} (h : atParam x φ) : Function.Injective (q x) := by
  have hn := Multiset.nodup_of_le (H.one x φ h) (H.nodup x φ h)
  exact fun _ _ => Multiset.inj_on_of_nodup_map hn _ (by simp) _ (by simp)

theorem TemperedBounds.separate (H : TemperedBounds B atParam q)
    {x y : X} {φ : TemperedBlockMultiset W} (hx : atParam x φ) (hy : atParam y φ) (hne : x ≠ y)
    (r : R x) (u : R y) : q x r ≠ q y u := by
  have hn := Multiset.nodup_of_le (H.two x y φ hx hy hne) (H.nodup x φ hx)
  apply Multiset.disjoint_iff_ne.mp (Multiset.disjoint_of_nodup_add hn)
  · exact Multiset.mem_map.mpr ⟨r, by simp, rfl⟩
  · exact Multiset.mem_map.mpr ⟨u, by simp, rfl⟩

end Tempered

namespace MixedInputs
variable {W : Type w} {G₀ : Type g₀} [Group G₀] [TopologicalSpace G₀]
  {G : Type g} [Group G] [TopologicalSpace G]
  {A : Type a} [AddCommGroup A] {A' : Type b} [AddCommGroup A']
  {L : PairedPacket.{_,a,l} (IrreducibleIsoClass.{0,g₀,v₀} ℂ G₀) A}
  {P : PairedPacket.{_,b,p} (IrreducibleIsoClass.{0,g,v} ℂ G) A'}
  {B : MixedBlocks W} {D : InductionData.{_,_,a,b,l,p,k} L P}
  (H : MixedInputs.{w,g₀,v₀,g,v,a,b,c,l,p,k,s,t,i,d} B D)

/-- At a non-tempered coordinate the entire signed correction vanishes,
whereas any occurrence in the mixed packet contributes positively. -/
theorem residual {z} (hz : z ∈ L.Support) (hn : H.param₀ z = none) :
    ∃ σ, z = (H.standard σ).label := by
  have he := DFunLike.congr_fun H.transfer z
  simp only [Finsupp.finsetSum_apply, Finsupp.add_apply] at he
  have hzero : (∑ j, Finsupp.single (H.correction.label j) (H.sign j) z) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have hne : H.correction.label j ≠ z := by
      intro h
      have ht := H.diagonal j
      rw [h, hn] at ht
      contradiction
    exact Finsupp.single_eq_of_ne hne.symm
  have hp : 0 < ∑ j, Finsupp.single (L.label j) (1 : ℤ) z := by
    obtain ⟨j, hj⟩ := hz
    apply Finset.sum_pos'
    · intro a _
      rw [Finsupp.single_apply]
      split <;> simp
    · exact ⟨j, Finset.mem_univ _, by rw [hj, Finsupp.single_eq_same]; decide⟩
  rw [hzero, add_zero] at he
  by_contra! hall
  have hempty : (∑ σ, (H.standard σ).factors z) = 0 := by
    apply Finset.sum_eq_zero
    intro σ _
    by_contra h
    exact H.other σ z h (hall σ) hn
  exact hp.ne' (he.symm.trans hempty)

/-- The smaller tempered packet separates the head classes within one
source sum, by uniqueness of the Langlands data. -/
theorem outer_injective (σ : H.SigmaClass) : Function.Injective (fun r => (H.outer σ r).label) := by
  intro r u he
  exact H.smaller.injective (x := σ) (φ := B.base) rfl (H.uniqueness σ σ r u he)

/-- Description of a non-tempered induction by its surviving head classes. -/
theorem non_tempered {z} (hz : z ∈ L.Support) (hn : H.param₀ z = none) :
    ∃ σ, z = (H.standard σ).label ∧
      (∀ r, ∃ i, D.label z r = (H.outer σ i).label) ∧ Function.Injective (D.label z) := by
  obtain ⟨σ, rfl⟩ := H.residual hz hn
  exact ⟨σ, rfl, (H.quotient σ hz hn).heads (H.outer_injective σ)⟩

theorem status {z} (hz : z ∈ L.Support) (r : D.Summand z) :
    H.param (D.label z r) = none ↔ H.param₀ z = none := by
  cases hh : H.param₀ z with
  | none =>
    obtain ⟨σ, _, h, _⟩ := H.non_tempered hz hh
    obtain ⟨i, hi⟩ := h r
    rw [hi, H.positive]
  | some φ => simp only [H.extendsParam z hz φ hh r, reduceCtorEq]

include H in
theorem free : D.MultiplicityFree := by
  intro z hz
  cases hh : H.param₀ z with
  | some φ => exact H.tempered.injective (φ := φ) (x := z) ⟨hz, hh⟩
  | none =>
    obtain ⟨_, _, _, hinj⟩ := H.non_tempered hz hh
    exact hinj

include H in
theorem disjoint : D.Disjoint := by
  intro z hz y hy hne r u hcommon
  have ht : H.param₀ z = none ↔ H.param₀ y = none := by
    rw [← H.status hz r, ← H.status hy u, hcommon]
  cases he : H.param₀ z with
  | some φ =>
    cases he' : H.param₀ y with
    | none =>
      have h := ht.mpr he'
      rw [he] at h
      contradiction
    | some φ' =>
      have hp := H.extendsParam z hz φ he r
      rw [hcommon, H.extendsParam y hy φ' he' u] at hp
      have hφ : φ' = φ := B.extend_injective (Option.some.inj hp)
      subst φ'
      exact H.tempered.separate (φ := φ) ⟨hz, he⟩ ⟨hy, he'⟩ hne r u hcommon
  | none =>
    obtain ⟨σ, hσ, hr, _⟩ := H.non_tempered hz he
    obtain ⟨τ, hτ, hu, _⟩ := H.non_tempered hy (ht.mp he)
    obtain ⟨i, hi⟩ := hr r
    obtain ⟨j, hj⟩ := hu u
    have hστ : σ ≠ τ := by
      intro e
      exact hne (hσ.trans ((congrArg (fun a => (H.standard a).label) e).trans hτ.symm))
    have hinner := H.uniqueness σ τ i j (hi.symm.trans (hcommon.trans hj))
    exact H.smaller.separate (φ := B.base) rfl rfl hστ i j hinner

end MixedInputs

/-- AGIKMS Lemma 7.6.1 with the explicit local inputs of `MixedInputs`. -/
theorem mixedInduction : MixedInductionStatement.{w,g₀,v₀,g,v,a,b,c,l,p,k,s,t,i,d} := by
  intro W G₀ _ _ G _ _ A _ A' _ L P B D H
  refine ⟨?_, fun _ hz r => H.status hz r, H.free, H.disjoint⟩
  intro z hz
  by_cases hn : H.param₀ z = none
  · exact .inr (H.residual hz hn)
  · exact .inl hn

end Langlands.Endoscopy.CoTempered
