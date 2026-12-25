import Langlands.Endoscopy.Tempered.GenericCopyStatement
import Langlands.Representation.Whittaker.Transport

/-! # Uniqueness of the generic image from multiplicity one -/
namespace Langlands.Endoscopy.Tempered
open Whittaker

universe g x v i y z

variable {G : Type g} [Group G] [TopologicalSpace G]
  {X : Type x} [AddCommGroup X] [Module ℂ X] {R : Representation ℂ G X}
  {Y : Type y} [AddCommGroup Y] [Module ℂ Y] {π : Representation ℂ G Y}

private theorem retract_irreducible (D : Splitting.{g,x,v,i} R)
    (j : π.IntertwiningMap R) [π.IsIrreducible] (hj : j ≠ 0) :
    ∃ p : R.IntertwiningMap π, Function.LeftInverse p j := by
  have hex : ∃ a, (D.proj a).comp j ≠ 0 := by
    by_contra! h
    apply hj
    ext y
    change j y = 0
    rw [← D.total (j y)]
    refine Finset.sum_eq_zero fun a _ => ?_
    have hz : D.proj a (j y) = 0 := congrArg (fun f => f y) (h a)
    rw [hz, map_zero]
  obtain ⟨a, ha⟩ := hex
  have := D.irr a
  have hbij := (Representation.IsIrreducible.bijective_or_eq_zero ((D.proj a).comp j)).resolve_right ha
  let e := ((D.proj a).comp j).ofBijective hbij
  exact ⟨e.symm.toIntertwiningMap.comp (D.proj a), e.toLinearEquiv.symm_apply_apply⟩

private theorem detects (D : Splitting.{g,x,v,i} R) (U : Subgroup G) (χ : U →* ℂˣ)
    (j : π.IntertwiningMap R) [π.IsIrreducible] [Nontrivial (functionals U χ π)]
    (hj : j ≠ 0) :
    ∃ (p : R.IntertwiningMap π) (Ω : functionals U χ R), Function.LeftInverse p j ∧
      (∃ y, Ω.val (j y) ≠ 0) ∧ ∀ x, p x = 0 → Ω.val x = 0 := by
  obtain ⟨p, hp⟩ := retract_irreducible D j hj
  obtain ⟨ℓ, hℓ⟩ := exists_ne (0 : functionals U χ π)
  refine ⟨p, functionalsComap p ℓ, hp, ?_, fun x hx => ?_⟩
  · by_contra! h
    apply hℓ
    refine Subtype.ext (LinearMap.ext fun y => ?_)
    change ℓ.val y = 0
    simpa only [functionalsComap_apply, hp y] using h y
  · rw [functionalsComap_apply, hx, map_zero]

/-- A generic irreducible copy exhausts the generic images if the whole
representation has a one-dimensional Whittaker space. -/
theorem genericCopy : GenericCopyStatement.{g,x,v,i,y,z} := by
  intro G _ _ X _ _ R D U χ Y _ _ π j hπ hgen hj
  obtain ⟨p, Ω, hp, ⟨y, hy⟩, hker⟩ := detects D U χ j hj
  have hΩ : Ω ≠ 0 := by
    intro h
    apply hy
    rw [h]
    rfl
  refine ⟨nontrivial_of_ne Ω 0 hΩ, ?_⟩
  intro hdim Z _ _ σ k hσ hσgen
  let E := k - j.comp (p.comp k)
  have hE : E = 0 := by
    by_contra hn
    obtain ⟨_, Λ, _, ⟨z, hz⟩, _⟩ := detects D U χ E hn
    have hzero : p (E z) = 0 := by
      change p (k z - j (p (k z))) = 0
      rw [map_sub, hp _, sub_self]
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' Ω hΩ).mp hdim Λ
    apply hz
    rw [← hc]
    change c * Ω.val (E z) = 0
    rw [hker _ hzero, mul_zero]
  rintro _ ⟨z, rfl⟩
  exact ⟨p (k z), (sub_eq_zero.mp (show k z - j (p (k z)) = 0 from
    congrArg (fun f => f z) hE)).symm⟩

end Langlands.Endoscopy.Tempered
