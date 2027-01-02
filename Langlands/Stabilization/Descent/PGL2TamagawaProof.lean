import Langlands.Stabilization.Descent.PGL2Tamagawa
import Langlands.Stabilization.Coefficient.KerOneProof
import Langlands.Endoscopy.LocalDuality.ComponentsProof
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # The dual-centre Tamagawa factors for the projective involution -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Coefficient Endoscopy.LocalDuality Representation
open scoped Classical

namespace PGL2Involution

variable {i : AlgebraicClosure ℚ} {N : Type} [AddCommGroup N]

private lemma moved_root (hi : i ^ 2 = -1) {σ : Γ} (hσ : σ i ≠ i) : σ i = -i := by
  have h : (σ i) ^ 2 = i ^ 2 := by rw [← map_pow, hi, map_neg, map_one]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp h).resolve_left hσ

private lemma exists_moving (hi : i ^ 2 = -1) : ∃ σ : Γ, σ i ≠ i := by
  by_contra! h
  obtain ⟨q, hq⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed i).mpr h
  have he : q ^ 2 = -1 := by
    apply (algebraMap ℚ (AlgebraicClosure ℚ)).injective
    rw [map_pow, hq, hi, map_neg, map_one]
  exact (by norm_num : (-1 : ℚ) < 0).not_ge (he ▸ sq_nonneg q)

/-- Let the nonidentity element of the quadratic quotient act by `s`. -/
private lemma action_of_involution (hi : i ^ 2 = -1) (s : Module.End ℤ N) (hs : s * s = 1) :
    ∃ ρ : Representation ℤ Γ N, ∀ σ m, ρ σ m = if σ i = i then m else s m := by
  let ρ : Representation ℤ Γ N := {
    toFun := fun σ => if σ i = i then 1 else s
    map_one' := by simp
    map_mul' := by
      intro σ τ
      change (if σ (τ i) = i then 1 else s) = _
      by_cases ht : τ i = i
      · simp [ht]
      by_cases hu : σ i = i
      · have h : σ (τ i) ≠ i := fun e => ht (σ.injective (e.trans hu.symm))
        simp [h, hu, ht]
      · have h : σ (τ i) = i := by rw [moved_root hi ht, map_neg, moved_root hi hu, neg_neg]
        simp [h, hu, ht, hs] }
  refine ⟨ρ, fun σ m => ?_⟩
  by_cases h : σ i = i <;> simp [ρ, h]

variable (ρ : Representation ℤ Γ N)

/-- The kernel may strictly contain the subgroup fixing the quadratic field. -/
private lemma quadratic_kernel (hi : i ^ 2 = -1) (h : ∀ σ : Γ, σ i = i → ρ σ = 1) :
    IsOpen (ρ.ker : Set Γ) ∧ IsCyclic (Γ ⧸ ρ.ker) := by
  constructor
  · let E := IntermediateField.adjoin ℚ ({i} : Set (AlgebraicClosure ℚ))
    refine Subgroup.isOpen_mono (fun σ hσ => h σ ?_) E.fixingSubgroup_isOpen
    exact (IntermediateField.mem_fixingSubgroup_iff E σ).mp hσ i
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton i))
  · obtain ⟨τ, ht⟩ := exists_moving hi
    refine ⟨⟨(τ : Γ ⧸ ρ.ker), fun x => ?_⟩⟩
    obtain ⟨σ, rfl⟩ := QuotientGroup.mk_surjective x
    by_cases hσ : σ i = i
    · exact ⟨0, (zpow_zero _).trans ((QuotientGroup.eq_one_iff σ).mpr (h σ hσ)).symm⟩
    refine ⟨1, (zpow_one _).trans ?_⟩
    apply QuotientGroup.eq.mpr
    apply h
    change τ.symm (σ i) = i
    rw [moved_root hi hσ, ← moved_root hi ht, AlgEquiv.symm_apply_apply]

variable {A : Type} [AddCommGroup A]

/-- A surjective invariant map exhibits the coinvariants if each kernel element
is already a single difference. -/
private lemma coinvariants_of_map (f : N →ₗ[ℤ] A) (hs : Function.Surjective f)
    (hf : ∀ σ m, f (ρ σ m) = f m)
    (hk : ∀ m, f m = 0 → ∃ σ x, ρ σ x - x = m) :
    Nonempty (Coinvariants ρ ≃ₗ[ℤ] A) := by
  let g := Coinvariants.lift ρ f (fun σ => LinearMap.ext (hf σ))
  refine ⟨LinearEquiv.ofBijective g ⟨?_, ?_⟩⟩
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    obtain ⟨m, rfl⟩ := Coinvariants.mk_surjective ρ y
    obtain ⟨σ, x, hx⟩ := hk m hy
    exact (Coinvariants.mk_eq_zero ρ).mpr (Coinvariants.mem_ker_of_eq σ x m hx)
  · intro a
    obtain ⟨m, rfl⟩ := hs a
    exact ⟨Coinvariants.mk ρ m, rfl⟩

private lemma torsion_card_two : Nat.card (Submodule.torsion ℤ (ZMod 2)) = 2 := by
  have ht : Submodule.torsion ℤ (ZMod 2) = ⊤ := by
    apply eq_top_iff.mpr
    intro a _
    refine ⟨⟨2, mem_nonZeroDivisors_of_ne_zero (by decide)⟩, ?_⟩
    change (2 : ℤ) • a = 0
    rw [zsmul_eq_mul, Int.cast_ofNat, show (2 : ZMod 2) = 0 by decide, zero_mul]
  rw [ht, Nat.card_congr Submodule.topEquiv.toEquiv, Nat.card_zmod]

private lemma torsion_card_one : Nat.card (Submodule.torsion ℤ ℤ) = 1 := by
  rw [Submodule.isTorsionFree_iff_torsion_eq_bot.mp inferInstance]
  exact Nat.card_of_subsingleton (0 : (⊥ : Submodule ℤ ℤ))

variable [Module.Finite ℤ N]

/-- Compute the numerator in coordinates on the coinvariants. -/
private lemma dual_components_card (e : Coinvariants ρ ≃ₗ[ℤ] A) :
    Nat.card (Components ρ) = Nat.card (Submodule.torsion ℤ A) := by
  obtain ⟨ht, _, d, _⟩ := componentDuality ρ
  rw [Nat.card_congr d.toEquiv, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity _ ℂ]
  change Nat.card (TorsionCoinvariants ρ) = _
  refine Nat.card_congr (Equiv.subtypeEquiv e.toEquiv fun x => ?_)
  change x ∈ Submodule.torsion ℤ (Coinvariants ρ) ↔ e x ∈ Submodule.torsion ℤ A
  rw [Submodule.mem_torsion_iff, Submodule.mem_torsion_iff]
  refine exists_congr fun a => ?_
  change (a : ℤ) • x = 0 ↔ (a : ℤ) • e x = 0
  rw [← map_smul, map_eq_zero_iff _ e.injective]

private lemma tamagawa_of_coinvariants {n : ℕ} (hi : i ^ 2 = -1)
    (h : ∀ σ : Γ, σ i = i → ρ σ = 1) (hn : Nat.card (Submodule.torsion ℤ A) = n)
    (he : Nonempty (Coinvariants ρ ≃ₗ[ℤ] A)) : Tamagawa ρ n := by
  obtain ⟨e⟩ := he
  obtain ⟨ho, hc⟩ := quadratic_kernel ρ hi h
  have := (kerOneFacts ρ ho).2 hc
  have hk := Nat.card_of_subsingleton (0 : kerOne ρ ho)
  have ht := (dual_components_card ρ e).trans hn
  exact ⟨ho, ht, hk, by rw [tauOne, ht, hk, Nat.cast_one, div_one]⟩

private lemma trivial_case {n : ℕ} (e : N ≃ₗ[ℤ] A) (h : ∀ σ, ρ σ = 1)
    (hn : Nat.card (Submodule.torsion ℤ A) = n) : Tamagawa ρ n := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) zero_lt_two
  apply tamagawa_of_coinvariants ρ hi (fun σ _ => h σ) hn
  refine coinvariants_of_map ρ e.toLinearMap e.surjective (fun σ m => by rw [h σ]; rfl) ?_
  intro m hm
  exact ⟨1, 0, by rw [map_zero, sub_zero]; exact e.injective ((map_zero e).trans hm.symm)⟩

/-- In the sign coordinate the coinvariant projection is reduction modulo two. -/
private lemma sign_case (h : TorusCharacters ρ) : Tamagawa ρ 2 := by
  obtain ⟨i, hi, e, he⟩ := h
  refine tamagawa_of_coinvariants ρ hi ?_ torsion_card_two ?_
  · intro σ hσ
    exact LinearMap.ext fun m => e.injective (by rw [he, ite_eq_left hσ]; rfl)
  let f := (Int.castRingHom (ZMod 2)).toAddMonoidHom.toIntLinearMap ∘ₗ e.toLinearMap
  refine coinvariants_of_map ρ f (ZMod.intCast_surjective.comp e.surjective) ?_ ?_
  · intro σ m
    change (↑(e (ρ σ m)) : ZMod 2) = ↑(e m)
    rw [he]
    split
    · rfl
    · rw [Int.cast_neg, ZMod.neg_eq_self_mod_two]
  · intro m hm
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (e m) 2).mp hm
    obtain ⟨σ, hσ⟩ := exists_moving hi
    refine ⟨σ, e.symm (-k), e.injective ?_⟩
    rw [map_sub, he, ite_eq_right hσ, e.apply_symm_apply, hk]
    omega

/-- On the permutation lattice, take the sum. Its kernel consists of the
swap differences of pairs of the form `(0, a)`. -/
private lemma permutation_case (hi : i ^ 2 = -1) (e : N ≃ₗ[ℤ] ℤ × ℤ)
    (he : ∀ σ : Γ, ∀ m, e (ρ σ m) = if σ i = i then e m else (e m).swap) :
    Tamagawa ρ 1 := by
  refine tamagawa_of_coinvariants ρ hi ?_ torsion_card_one ?_
  · intro σ hσ
    exact LinearMap.ext fun m => e.injective (by rw [he, ite_eq_left hσ]; rfl)
  let f := (LinearMap.fst ℤ ℤ ℤ + LinearMap.snd ℤ ℤ ℤ) ∘ₗ e.toLinearMap
  have hf (m : N) : f m = (e m).1 + (e m).2 := rfl
  refine coinvariants_of_map ρ f ?_ ?_ ?_
  · intro a
    exact ⟨e.symm (a, 0), by rw [hf, e.apply_symm_apply, add_zero]⟩
  · intro σ m
    rw [hf, hf, he]
    split
    · rfl
    · exact add_comm _ _
  · intro m hm
    obtain ⟨σ, hσ⟩ := exists_moving hi
    refine ⟨σ, e.symm (0, (e m).1), e.injective ?_⟩
    rw [map_sub, he, ite_eq_right hσ, e.apply_symm_apply]
    rw [hf] at hm
    exact Prod.ext (sub_zero _) ((zero_sub _).trans (neg_eq_of_add_eq_zero_right hm))

end PGL2Involution

open PGL2Involution

theorem pgl2Tamagawa : PGL2TamagawaStatement := by
  obtain ⟨i, hi⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure ℚ) zero_lt_two
  obtain ⟨ρs, hs⟩ := action_of_involution hi (-1 : Module.End ℤ ℤ) (by simp)
  obtain ⟨ρp, hp⟩ := action_of_involution hi (LinearEquiv.prodComm ℤ ℤ ℤ).toLinearMap
    (LinearMap.ext fun _ => rfl)
  refine ⟨⟨⟨LinearEquiv.refl _ _⟩, fun _ => rfl⟩, ⟨ρs, i, hi, LinearEquiv.refl _ _, hs⟩,
    .inl ⟨⟨LinearEquiv.refl _ _⟩, fun _ => rfl⟩,
    ⟨ρp, .inr ⟨i, hi, LinearEquiv.refl _ _, hp⟩⟩, ?_⟩
  intro N _ _ ρ
  constructor
  · rintro (⟨⟨e⟩, h⟩ | h)
    · exact trivial_case ρ e h torsion_card_two
    · exact sign_case ρ h
  · rintro (⟨⟨e⟩, h⟩ | ⟨j, hj, e, h⟩)
    · exact trivial_case ρ e h torsion_card_one
    · exact permutation_case ρ hj e h

end Langlands.Stabilization.Descent
