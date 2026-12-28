import Langlands.Endoscopy.Weighted.TorusResidueQuotient
import Mathlib.RepresentationTheory.Coinvariants

/-! # The arithmetic endomorphism of inertia coinvariants -/

noncomputable section
open Representation
open scoped nonZeroDivisors

namespace Langlands.Endoscopy.Weighted.TorusIndex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {Γ X : Type*} [Group Γ] [AddCommGroup X] (ρ : Representation ℤ Γ X)
  (I : Subgroup Γ) [hn : I.Normal] (φ : Γ) (q : ℕ)

abbrev restriction : Representation ℤ I X := ρ.comp I.subtype

/-- Arithmetic Frobenius on the full inertia coinvariants. -/
def onInertia : Module.End ℤ (Coinvariants (restriction ρ I)) :=
  Coinvariants.lift _ ((Coinvariants.mk (restriction ρ I)).comp (ρ φ)) fun i => by
    apply LinearMap.ext
    intro x
    let j : I := ⟨φ * i.val * φ⁻¹, hn.conj_mem _ i.property φ⟩
    have he : ρ φ (ρ i.val x) = restriction ρ I j (ρ φ x) := by
      change ρ φ (ρ i.val x) = ρ (φ * i.val * φ⁻¹) (ρ φ x)
      rw [← Module.End.mul_apply, ← map_mul, ← Module.End.mul_apply, ← map_mul,
        inv_mul_cancel_right]
    change Coinvariants.mk (restriction ρ I) (ρ φ (ρ i.val x)) = _
    rw [he, Coinvariants.mk_self_apply]
    rfl

local notation "P" => Coinvariants.mk (restriction ρ I)

theorem onInertia_mk (x : X) : onInertia ρ I φ (P x) = P (ρ φ x) := rfl

/-- The cokernel gives the compact index, while the kernel lies in torsion. -/
def difference : Module.End ℤ (Coinvariants (restriction ρ I)) :=
  onInertia ρ I φ - q • LinearMap.id

theorem difference_mk (x : X) : difference ρ I φ q (P x) = P (ρ φ x - q • x) := by
  rw [map_sub, map_nsmul]
  rfl

omit [I.Normal] in
theorem inertia_le : Coinvariants.ker (restriction ρ I) ≤ relations ρ I φ q := by
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨i,x⟩,rfl⟩
  exact Submodule.subset_span (Or.inl ⟨i.val,i.property,x,rfl⟩)

local notation "D" => difference ρ I φ q

theorem ker_projection :
    LinearMap.ker ((LinearMap.range D).mkQ.comp P) = relations ρ I φ q := by
  apply le_antisymm
  · intro x hx
    have hr : P x ∈ LinearMap.range D := (Submodule.Quotient.mk_eq_zero _).mp hx
    obtain ⟨z,hz⟩ := hr
    obtain ⟨y,rfl⟩ := Coinvariants.mk_surjective _ z
    rw [difference_mk] at hz
    have he := inertia_le ρ I φ q ((Coinvariants.mk_eq_iff _).mp hz.symm)
    have hy : ρ φ y - q • y ∈ relations ρ I φ q :=
      Submodule.subset_span (Or.inr ⟨y,rfl⟩)
    simpa only [sub_add_cancel] using (relations ρ I φ q).add_mem he hy
  · apply Submodule.span_le.mpr
    intro x hx
    change (LinearMap.range D).mkQ (P x) = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    rcases hx with ⟨i,hi,y,rfl⟩ | ⟨y,rfl⟩
    · rw [map_sub, show P (ρ i y) = P y from
        Coinvariants.mk_self_apply (restriction ρ I) ⟨i,hi⟩ y, sub_self]
      exact Submodule.zero_mem _
    · exact ⟨P y,difference_mk ρ I φ q y⟩

def cokernelEquiv :
    ResidueQuotient ρ I φ q ≃ₗ[ℤ] (Coinvariants (restriction ρ I) ⧸ LinearMap.range D) := by
  unfold ResidueQuotient
  rw [← ker_projection]
  exact LinearMap.quotKerEquivOfSurjective _
    ((LinearMap.range D).mkQ_surjective.comp (Coinvariants.mk_surjective _))

theorem kernel_killed {m : ℕ} (hm : 0 < m) (hq : 1 < q) (h : ∀ x, ρ (φ ^ m) x = x)
    (z : LinearMap.ker D) : (q ^ m - 1) • z = 0 := by
  have hz : onInertia ρ I φ z.val = q • z.val :=
    sub_eq_zero.mp (LinearMap.mem_ker.mp z.property)
  have he : q ^ m • z.val = z.val := by
    obtain ⟨x,hx⟩ := Coinvariants.mk_surjective (restriction ρ I) z.val
    have hp (j : ℕ) : P (ρ (φ ^ j) x) = q ^ j • z.val := by
      induction j with
      | zero => simp [hx]
      | succ j ih =>
        rw [pow_succ' φ, map_mul, Module.End.mul_apply, ← onInertia_mk,
          ih, map_nsmul, hz, smul_smul, pow_succ]
    rw [← hp, h, hx]
  apply Subtype.ext
  change (q ^ m - 1) • z.val = 0
  apply add_right_cancel (b := z.val)
  rw [← succ_nsmul, Nat.sub_add_cancel (Nat.one_lt_pow hm.ne' hq).le, he, zero_add]

private theorem finite_killed {Y : Type*} [AddCommGroup Y] [Module.Finite ℤ Y]
    (S : Submodule ℤ Y) (n : ℕ) (hn : 0 < n) (h : ∀ y : S, n • y = 0) : Finite S := by
  apply Module.finite_of_fg_torsion
  intro y
  refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (by exact_mod_cast hn.ne')⟩, ?_⟩
  change (n : ℤ) • y = 0
  rw [natCast_zsmul]
  exact h y

theorem finite_kernel [Module.Finite ℤ X] {m : ℕ} (hm : 0 < m) (hq : 1 < q)
    (h : ∀ x, ρ (φ ^ m) x = x) : Finite (LinearMap.ker D) := by
  have : Module.Finite ℤ (Coinvariants (restriction ρ I)) :=
    Module.Finite.of_surjective (Coinvariants.mk _) (Coinvariants.mk_surjective _)
  exact finite_killed _ _ (Nat.sub_pos_of_lt (Nat.one_lt_pow hm.ne' hq))
    (kernel_killed ρ I φ q hm hq h)

end Langlands.Endoscopy.Weighted.TorusIndex
