import Langlands.BushnellKutzko.ConjugateRepresentationTransport
import Langlands.BushnellKutzko.GLSimpleTypes

/-! # Conjugacy of subgroup–representation pairs in group coordinates -/

noncomputable section

open Langlands.Group.RelativeWeyl

namespace Langlands.BushnellKutzko

section Group

variable {G : Type*} [Group G] {J K H : Subgroup G}
  {W X Y : Type*} [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]
  {ρ : Representation ℂ J W} {σ : Representation ℂ K X} {τ : Representation ℂ H Y}

/-- Conjugacy of pairs means that a subgroup isomorphism induced by inner conjugation
has an intertwining linear equivalence. -/
theorem areConjugatePairs_iff_intertwining_equiv : AreConjugatePairs ρ σ ↔
    ∃ (g : G) (f : J ≃* K) (e : W ≃ₗ[ℂ] X),
      (∀ j, (f j : G) = g * j * g⁻¹) ∧ (∀ j w, e (ρ j w) = σ (f j) (e w)) := by
  constructor
  · rintro ⟨g, h, ⟨e⟩⟩
    let f := conjEquivOfEq g h.symm
    refine ⟨g, f, e.toLinearEquiv, fun j => coe_conjEquivOfEq g h.symm j, ?_⟩
    intro j w
    have he := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap (f j) w
    have hf : (MulEquiv.subgroupCongr h).symm (f j) = conjSubgroupEquiv g J j :=
      Subtype.ext rfl
    simpa only [Representation.Equiv.toLinearEquiv_apply, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, hf,
      conjRepresentation_conjSubgroupEquiv] using he
  · rintro ⟨g, f, e, hf, he⟩
    have h : conjugateSubgroup g J = K := by
      ext x
      rw [mem_conjSubgroup]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact hf ⟨j, hj⟩ ▸ (f ⟨j, hj⟩).property
      · intro hx
        obtain ⟨j, hj⟩ := f.surjective ⟨x, hx⟩
        exact ⟨j, j.property, (hf j).symm.trans (congrArg Subtype.val hj)⟩
    refine ⟨g, h, ⟨Representation.Equiv.mk e (fun k => LinearMap.ext fun w => ?_)⟩⟩
    obtain ⟨j, rfl⟩ := f.surjective k
    have hfj : (MulEquiv.subgroupCongr h).symm (f j) = conjSubgroupEquiv g J j :=
      Subtype.ext (hf j)
    simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      hfj, conjRepresentation_conjSubgroupEquiv] using he j w

/-- An isomorphism of pairs is conjugacy by the identity. -/
theorem IsPairIsomorphic.areConjugatePairs (h : IsPairIsomorphic ρ σ) : AreConjugatePairs ρ σ := by
  obtain ⟨h, ⟨e⟩⟩ := h
  cases h
  exact areConjugatePairs_iff_intertwining_equiv.mpr
    ⟨1, MulEquiv.refl J, e.toLinearEquiv, by simp,
      fun j w => Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap j w⟩

/-- Inverting the conjugator and the intertwiners reverses conjugacy. -/
theorem AreConjugatePairs.symm (h : AreConjugatePairs ρ σ) : AreConjugatePairs σ ρ := by
  obtain ⟨g, f, e, hf, he⟩ := areConjugatePairs_iff_intertwining_equiv.mp h
  refine areConjugatePairs_iff_intertwining_equiv.mpr ⟨g⁻¹, f.symm, e.symm, ?_, ?_⟩
  · intro k
    obtain ⟨j, rfl⟩ := f.surjective k
    rw [MulEquiv.symm_apply_apply, hf, inv_inv]
    group
  · intro k x
    obtain ⟨j, rfl⟩ := f.surjective k
    obtain ⟨w, rfl⟩ := e.surjective x
    rw [MulEquiv.symm_apply_apply, ← he, LinearEquiv.symm_apply_apply,
      LinearEquiv.symm_apply_apply]

/-- Composing conjugators and intertwiners composes conjugacies of pairs. -/
theorem AreConjugatePairs.trans (h : AreConjugatePairs ρ σ) (h' : AreConjugatePairs σ τ) :
    AreConjugatePairs ρ τ := by
  obtain ⟨g, f, e, hf, he⟩ := areConjugatePairs_iff_intertwining_equiv.mp h
  obtain ⟨g', f', e', hf', he'⟩ := areConjugatePairs_iff_intertwining_equiv.mp h'
  refine areConjugatePairs_iff_intertwining_equiv.mpr ⟨g' * g, f.trans f', e.trans e', ?_, ?_⟩
  · intro j
    rw [MulEquiv.trans_apply, hf', hf]
    group
  · intro j w
    rw [MulEquiv.trans_apply, LinearEquiv.trans_apply, he, he', LinearEquiv.trans_apply]

end Group

/-- Conjugacy of representations transported to the automorphism group gives conjugacy
of the original pairs in the matrix group. -/
theorem areConjugatePairs_of_glRepresentationToAut {F : Type*} [Field F] [TopologicalSpace F]
    {n : ℕ} {J K : Subgroup (GeneralLinear n F)} {ρ : SmoothRep ℂ J} {σ : SmoothRep ℂ K}
    (h : AreConjugatePairs (glRepresentationToAut ρ) (glRepresentationToAut σ)) :
    AreConjugatePairs ρ.representation σ.representation := by
  obtain ⟨g, f, e, hf, he⟩ := areConjugatePairs_iff_intertwining_equiv.mp h
  let equiv := Matrix.GeneralLinearGroup.toLin (n := Fin n) (R := F)
  let f' := (glSubgroupToAutEquiv J).trans (f.trans (glSubgroupToAutEquiv K).symm)
  refine areConjugatePairs_iff_intertwining_equiv.mpr ⟨equiv.symm g, f', e, ?_, ?_⟩
  · intro j
    apply equiv.injective
    have hval (k : K) : ↑(glSubgroupToAutEquiv K k) = equiv (k : GeneralLinear n F) := rfl
    rw [map_mul, map_mul, map_inv, equiv.apply_symm_apply, ← hval]
    change (↑(glSubgroupToAutEquiv K ((glSubgroupToAutEquiv K).symm
      (f (glSubgroupToAutEquiv J j)))) : (Module.End F (Fin n → F))ˣ) = _
    rw [MulEquiv.apply_symm_apply, hf]
    rfl
  · intro j w
    have H := he (glSubgroupToAutEquiv J j) w
    rw [glRepresentationToAut_apply] at H
    have hfj : glSubgroupToAutEquiv K (f' j) = f (glSubgroupToAutEquiv J j) := by simp [f']
    rw [← hfj, glRepresentationToAut_apply] at H
    exact H

end Langlands.BushnellKutzko
