import Langlands.Stabilization.Geometric.Descent.ParameterComponents
import Langlands.Stabilization.Coefficient.KerOneProof

/-! # The arithmetic factor after the twist sum -/

noncomputable section

open CategoryTheory Langlands.Galois Langlands.GaloisCohomology Langlands.ProfiniteCohomology
open Langlands.Endoscopy.LocalDuality Representation
open scoped Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.Parameter

open Coefficient Langlands.Stabilization.Descent

variable {F : Type} [Field F] [NumberField F]

section Sequence

variable {A B : Rep.{0} ℤ Gal(AlgebraicClosure F/F)} [IsSmoothRep A] [IsSmoothRep B]
  (f : A ⟶ B)

/-- Obstruction to lifting a locally trivial cohomology class of the descendant centre. -/
abbrev Obstruction := (shaOne B) ⧸ (shaMap f).range

/-- For locally trivial classes the obstruction vanishes precisely for liftable parameters. -/
theorem obstruction_zero_iff (a : cocycles B 1) (ha : a ∈ localKernel B) :
    (QuotientAddGroup.mk' (shaMap f).range ⟨cohomologyπ B 1 a, ha⟩ : Obstruction f) = 0 ↔
      (lifts f a).Nonempty := by
  rw [lifts_iff_mem_range f a ha]
  exact QuotientAddGroup.eq_zero_iff _

theorem twist_order (hf : Function.Injective f.hom) :
    Nat.card (twists f) = Nat.card (shaMap f).ker * Nat.card (fixedMap f).range := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (connecting f hf).ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (connecting f hf)).toEquiv,
    range_connecting f hf, ker_connecting f hf]

/-- Cross-multiplied count, before division by the Tamagawa denominators. -/
theorem order_identity (hf : Function.Injective f.hom) (c d : ℕ)
    (hi : d = Nat.card (fixedMap f).range * c) :
    c * Nat.card (shaOne B) * Nat.card (twists f) =
      Nat.card (Obstruction f) * Nat.card (shaOne A) * d := by
  have hA : Nat.card (shaOne A) = Nat.card (shaMap f).range * Nat.card (shaMap f).ker := by
    rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (shaMap f).ker,
      Nat.card_congr (QuotientAddGroup.quotientKerEquivRange (shaMap f)).toEquiv]
  have hB : Nat.card (shaOne B) = Nat.card (Obstruction f) * Nat.card (shaMap f).range :=
    AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (shaMap f).range
  rw [hB, twist_order f hf, hA, hi]
  ring

end Sequence

variable {X M : Type} [AddCommGroup X] [AddCommGroup M]
  (ρ : Representation ℤ Gal(AlgebraicClosure F/F) X)
  (σ : Representation ℤ Gal(AlgebraicClosure F/F) M)
  (hρ : IsOpen (ρ.ker : Set Gal(AlgebraicClosure F/F)))
  (hσ : IsOpen (σ.ker : Set Gal(AlgebraicClosure F/F)))
  (p : X →ₗ[ℤ] M) (hp : ∀ g x, p (ρ g x) = σ g (p x))
  (hs : Function.Surjective p)
  (he : ∀ x, p x = 0 → (∀ g, ρ g x = x) → x ∈ Submodule.torsion ℤ X)

include hρ hp he in
/-- Averaging reduces the torsion condition of `component_index` to fixed vectors. -/
theorem torsion_of_invariant_kernel (x : X) (hx : p x = 0) :
    Coinvariants.mk ρ x ∈ Submodule.torsion ℤ _ := by
  let : Finite (Gal(AlgebraicClosure F/F) ⧸ ρ.ker) := ρ.ker.quotient_finite_of_isOpen hρ
  let := Fintype.ofFinite (Gal(AlgebraicClosure F/F) ⧸ ρ.ker)
  let τ := QuotientGroup.lift ρ.ker ρ (le_refl _)
  let y := ∑ q, τ q x
  have hy : p y = 0 := by
    unfold y
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro q _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    change p (ρ g x) = 0
    rw [hp, hx, map_zero]
  have hfix (g : Gal(AlgebraicClosure F/F)) : ρ g y = y := by
    unfold y
    rw [map_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft (QuotientGroup.mk g)) _ _ fun q => ?_
    change τ (QuotientGroup.mk g) (τ q x) = τ (QuotientGroup.mk g * q) x
    rw [map_mul]
    rfl
  have hq (q : Gal(AlgebraicClosure F/F) ⧸ ρ.ker) :
      Coinvariants.mk ρ (τ q x) = Coinvariants.mk ρ x := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact Coinvariants.mk_self_apply ρ g x
  obtain ⟨n, hn⟩ := he y hy hfix
  change n.val • y = 0 at hn
  have hm := congrArg (Coinvariants.mk ρ) hn
  simp only [map_smul, y, map_sum, hq, Finset.sum_const, Finset.card_univ, map_zero] at hm
  let d := Fintype.card (Gal(AlgebraicClosure F/F) ⧸ ρ.ker)
  refine ⟨n * ⟨(d : ℤ), mem_nonZeroDivisors_of_ne_zero (by unfold d; positivity)⟩, ?_⟩
  change (n.val * (d : ℤ)) • Coinvariants.mk ρ x = 0
  rw [mul_smul, natCast_zsmul]
  exact hm

variable [Module.Finite ℤ X] [Module.Finite ℤ M]

include hs he in
/-- The twist group is finite and the prefactor in (6.6) is the order of the
cokernel on the two localization kernels, in the dual-centre expression for τ. -/
theorem tamagawa_order :
    letI := centreRep_smooth ρ hρ
    letI := centreRep_smooth σ hσ
    let f := dualCharacterMap ρ σ p hp
    Finite (twists f) ∧
      tauOne σ hσ * (tauOne ρ hρ)⁻¹ * (Nat.card (twists f) : ℚ) =
        (Nat.card (Obstruction f) : ℚ) := by
  let := centreRep_smooth ρ hρ
  let := centreRep_smooth σ hσ
  let f := dualCharacterMap ρ σ p hp
  have hf := dual_injective ρ σ p hp hs
  have hi := component_index ρ σ p hp hs (torsion_of_invariant_kernel ρ σ hρ p hp he)
  have hid := order_identity f hf _ _ hi
  have : Finite (Components σ) := (componentDuality σ).2.1
  have : Finite (Components ρ) := (componentDuality ρ).2.1
  have : Finite (shaOne (centreRep σ)) := (kerOneFacts σ hσ).1
  have : Finite (shaOne (centreRep ρ)) := (kerOneFacts ρ hρ).1
  have hA : 0 < Nat.card (shaOne (centreRep σ)) := Nat.card_pos
  have hD : 0 < Nat.card (Components ρ) := Nat.card_pos
  constructor
  · apply Nat.finite_of_card_ne_zero
    intro hz
    rw [hz, mul_zero] at hid
    exact (Nat.mul_pos (Nat.mul_pos (Nat.card_pos (α := Obstruction f)) hA) hD).ne hid
  · change (Nat.card (Components σ) : ℚ) / Nat.card (shaOne (centreRep σ)) *
        ((Nat.card (Components ρ) : ℚ) / Nat.card (shaOne (centreRep ρ)))⁻¹ *
          Nat.card (twists f) = (Nat.card (Obstruction f) : ℚ)
    rw [inv_div, div_mul_div_comm, div_mul_eq_mul_div, div_eq_iff (by positivity)]
    rw [← mul_assoc (Nat.card (Obstruction f) : ℚ)]
    exact_mod_cast hid

end Langlands.Stabilization.Geometric.Descent.Parameter
