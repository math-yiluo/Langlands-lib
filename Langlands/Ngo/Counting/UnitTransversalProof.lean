import Langlands.Ngo.Counting.UnitTransversal
import Langlands.Analysis.Local.QuotientCosetSum

/-! # Finite double coset representatives from twisted isomorphism classes -/

namespace Langlands.Ngo.Counting

open CategoryTheory MulAction Endoscopy.ActionOrbital QuotientIntegration

universe u v w t

variable {G : Type w} [Group G] {X : Type t} [MulAction G X] {x : X}
  {U : Set X} {K : Subgroup G}

private theorem test_of_mem (hU : ∀ k ∈ K, ∀ y ∈ U, k • y ∈ U)
    {g s : G} (hs : s⁻¹ • x ∈ U)
    (hg : Quotient.mk _ g ∈ cosetImage (stabilizer G x) K s) : g⁻¹ • x ∈ U := by
  obtain ⟨a, ha⟩ := (mem_cosetImage_iff _ _ _).mp hg
  have hax : a.val⁻¹ • x = x := (stabilizer G x).inv_mem a.property
  have h := hU _ (K.inv_mem ha) _ hs
  rw [mul_inv_rev, inv_inv, mul_smul, smul_inv_smul, mul_inv_rev, mul_smul, hax] at h
  exact h

private theorem transversal_of_finite_labels
    (hU : ∀ k ∈ K, ∀ y ∈ U, k • y ∈ U) {I : Type*} [Finite I]
    (f : {g : G // g⁻¹ • x ∈ U} → I)
    (hf : ∀ g s, f g = f s ↔ Quotient.mk _ g.val ∈ cosetImage (stabilizer G x) K s.val) :
    ∃ S : Finset G, IsUnitTransversal G x K U S := by
  classical
  let r : Set.range f → {g : G // g⁻¹ • x ∈ U} := fun i => i.property.choose
  have hr (i : Set.range f) : f (r i) = i.val := i.property.choose_spec
  let _ := Fintype.ofFinite (Set.range f)
  refine ⟨Finset.univ.image (fun i => (r i).val), ?_, ?_⟩
  · intro s hs t ht hne
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
    refine (cosetImage_eq_or_disjoint _ _ _ _).resolve_left fun he => ?_
    have hij : f (r i) = f (r j) :=
      (hf _ _).mpr (he ▸ mem_cosetImage_self _ _ _)
    rw [hr, hr] at hij
    exact hne (congrArg (fun k => (r k).val) (Subtype.ext hij))
  · intro g
    constructor
    · intro hg
      let i : Set.range f := ⟨f ⟨g, hg⟩, ⟨g, hg⟩, rfl⟩
      exact ⟨(r i).val, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
        (hf ⟨g, hg⟩ (r i)).mp (hr i).symm⟩
    · rintro ⟨s, hs, hg⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hs
      exact test_of_mem hU (r i).property hg

/-- Choose one supported group element for each isomorphism class met at the fixed twist. -/
theorem unitTransversal : UnitTransversalStatement.{u,v,w,t} := by
  intro P _ M _ σ τ he _ p G _ X _ x K U hU ρ hr e heq
  let D := {g : G // g⁻¹ • x ∈ U}
  let q (g : D) : ↥(TwistedCoset.locus K x U) :=
    ⟨QuotientGroup.mk g.val, g.val, rfl, g.property⟩
  let m (g : D) := e.symm (q g)
  have hm (g : D) : (e (m g)).val = QuotientGroup.mk g.val :=
    congrArg Subtype.val (e.apply_symm_apply (q g))
  let z (g : D) : TwistedGroupoid σ τ he :=
    ActionCategory.objEquiv P _ (⟨(m g).val, p, (m g).property⟩ : TwistedPoint σ τ he)
  apply transversal_of_finite_labels hU (fun g => toSkeleton (z g))
  intro g s
  rw [toSkeleton_eq_toSkeleton_iff, mem_cosetImage_iff]
  constructor
  · rintro ⟨i⟩
    have hi : (i.hom.hom : P) • (z g).back = (z s).back := i.hom.map_val
    obtain ⟨a, ha⟩ := (hr _).mpr (congrArg TwistedPoint.twist hi)
    have h : ρ a • (m g).val = (m s).val := by
      rw [ha]
      exact congrArg TwistedPoint.point hi
    have ht := (heq a _ _).mp h
    rw [hm, hm] at ht
    exact ⟨a, QuotientGroup.eq.mp ht.symm⟩
  · rintro ⟨a, ha⟩
    have ht : ρ a • (m g).val = (m s).val := by
      rw [heq, hm, hm]
      exact (QuotientGroup.eq.mpr ha).symm
    have h : ρ a • (z g).back = (z s).back :=
      TwistedPoint.ext ht ((hr _).mp ⟨a, rfl⟩)
    exact ⟨asIso (⟨ρ a, h⟩ : z g ⟶ z s)⟩

end Langlands.Ngo.Counting
