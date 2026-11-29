import Langlands.Representation.CyclicRestriction

/-!
# Two extensions of an irreducible representation differ by a character
-/

noncomputable section

namespace Langlands.BushnellKutzko

open Representation

universe uQ uV

variable {Q : Type uQ} [Group Q] {V : Type uV} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]

/-- **Twisting by a character.** Let `κ` and `η` be representations of `Q` on the same
finite-dimensional space which agree on a normal subgroup `N`, and suppose that `η` is irreducible
on `N`. Then `κ q = χ q • η q` for a character `χ` of `Q` trivial on `N`. -/
theorem exists_character_twist (N : Subgroup Q) [N.Normal] (κ η : Representation ℂ Q V)
    (hN : ∀ n ∈ N, κ n = η n) (hirr : Representation.IsIrreducible (η.comp N.subtype)) :
    ∃ χ : Q →* ℂˣ, (∀ n ∈ N, χ n = 1) ∧ ∀ q, κ q = ((χ q : ℂˣ) : ℂ) • η q := by
  classical
  have : Nontrivial V := 
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ N) (Representation.asModule (η.comp N.subtype))
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  -- the operator `η q⁻¹ κ q` commutes with `η` on `N`
  have hscalar (q : Q) : ∃ c : ℂ, η q⁻¹ * κ q = c • (1 : Module.End ℂ V) := by
    let f : Representation.IntertwiningMap (η.comp N.subtype) (η.comp N.subtype) :=
      { toLinearMap := η q⁻¹ * κ q
        isIntertwining' := fun n => by
          have hn' : q * (n : Q) * q⁻¹ ∈ N := Subgroup.Normal.conj_mem inferInstance _ n.2 q
          have h1 : κ q * κ (n : Q) = η (q * (n : Q) * q⁻¹) * κ q := by
            rw [← hN _ hn', ← map_mul, ← map_mul, inv_mul_cancel_right]
          change (η q⁻¹ * κ q) * η (n : Q) = η (n : Q) * (η q⁻¹ * κ q)
          calc (η q⁻¹ * κ q) * η (n : Q) = η q⁻¹ * (κ q * κ (n : Q)) := by
                rw [hN _ n.2, mul_assoc]
            _ = η q⁻¹ * (η (q * (n : Q) * q⁻¹) * κ q) := by rw [h1]
            _ = η (n : Q) * (η q⁻¹ * κ q) := by
                have hg : q⁻¹ * (q * (n : Q) * q⁻¹) = (n : Q) * q⁻¹ := by group
                rw [← mul_assoc, ← map_mul, hg, map_mul, mul_assoc] }
    obtain ⟨c, hc⟩ := CyclicRestriction.end_eq_smul_one (η.comp N.subtype) hirr f
    exact ⟨c, hc⟩
  choose c hc using hscalar
  have hκ (q : Q) : κ q = c q • η q := by
    have h := congrArg (fun T => η q * T) (hc q)
    simp only [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul, mul_smul_comm,
      mul_one] at h
    exact h
  -- `η q` is injective, so the scalar is determined
  have hcancel {a b : ℂ} (q : Q) (h : a • η q = b • η q) : a = b := by
    have h1 := LinearMap.congr_fun h (η q⁻¹ v₀)
    simp only [LinearMap.smul_apply, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel,
      map_one, Module.End.one_apply] at h1
    exact smul_left_injective ℂ hv₀ h1
  have hc0 (q : Q) : c q ≠ 0 := by
    intro h0
    have h1 := LinearMap.congr_fun (hκ q) (κ q⁻¹ v₀)
    rw [h0, zero_smul, LinearMap.zero_apply, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel,
      map_one, Module.End.one_apply] at h1
    exact hv₀ h1
  have hmul (q q' : Q) : c (q * q') = c q * c q' := by
    apply hcancel (q * q')
    rw [← hκ, map_mul, hκ, hκ, smul_mul_smul_comm, ← map_mul]
  have hNc (n : Q) (hn : n ∈ N) : c n = 1 := by
    apply hcancel n
    rw [← hκ, one_smul, hN n hn]
  refine ⟨{ toFun := fun q => Units.mk0 (c q) (hc0 q)
            map_one' := Units.ext (hNc 1 N.one_mem)
            map_mul' := fun q q' => Units.ext (hmul q q') }, fun n hn => Units.ext (hNc n hn),
    fun q => hκ q⟩

omit [FiniteDimensional ℂ V] in
/-- Pulling an irreducible representation back along a surjective homomorphism keeps it
irreducible: the invariant subspaces are the same. -/
theorem isIrreducible_comp_of_surjective {Q' : Type*} [Group Q'] (ρ : Representation ℂ Q V)
    (f : Q' →* Q) (hf : Function.Surjective f) (hρ : ρ.IsIrreducible) :
    Representation.IsIrreducible (ρ.comp f) := by
  let e : Subrepresentation (ρ.comp f) ≃o Subrepresentation ρ :=
    { toFun := fun S => ⟨S.toSubmodule, fun g v hv => by
        obtain ⟨h, rfl⟩ := hf g
        exact S.apply_mem_toSubmodule h hv⟩
      invFun := fun S => ⟨S.toSubmodule, fun h v hv => S.apply_mem_toSubmodule (f h) hv⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact e.isSimpleOrder_iff.mpr hρ

end Langlands.BushnellKutzko
