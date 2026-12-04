import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Fintype.Card

/-! # Integral generation by a uniformizer and a residue generator -/

namespace Langlands.BaseChange

universe u v

open IsLocalRing

/-- A uniformizer and any lift of a residue generator generate the upper integer ring.
The existence of a power divisible by the chosen lower uniformizer is expressed as
an equality in the upper ring. -/
theorem adjoin_uniformizer_residue_generator_eq_top
    (R : Type u) [CommRing R] [IsLocalRing R]
    (S : Type v) [CommRing S] [IsLocalRing S] [Algebra R S] [Module.Finite R S]
    [Algebra R (ResidueField S)] [IsScalarTower R S (ResidueField S)]
    (π a : S) (hπ : Ideal.span {π} = maximalIdeal S)
    (ha : Algebra.adjoin R {residue S a} = ⊤)
    (π₀ : R) (hπ₀ : π₀ ∈ maximalIdeal R)
    (e : ℕ) (c : S) (hRel : π ^ e = algebraMap R S π₀ * c) :
    Algebra.adjoin R ({π, a} : Set S) = ⊤ := by
  let A := Algebra.adjoin R ({π, a} : Set S)
  let res : S →ₐ[R] ResidueField S := IsScalarTower.toAlgHom R S (ResidueField S)
  have hres : ∀ x, res x = residue S x := fun _ => rfl
  have hπA : π ∈ A := Algebra.subset_adjoin (Set.mem_insert _ _)
  have haA : a ∈ A := Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  have hMap : A.map res = ⊤ := by
    apply top_unique
    rw [← ha]
    exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr ⟨a, haA, hres a⟩)
  have hStep (x : S) : ∃ b ∈ A, ∃ y : S, x = b + π * y := by
    have hx : res x ∈ A.map res := by rw [hMap]; exact Algebra.mem_top
    obtain ⟨b, hb, hbx⟩ := hx
    change residue S b = residue S x at hbx
    have hd : x - b ∈ maximalIdeal S := by
      apply (residue_eq_zero_iff _).mp
      rw [map_sub, hbx, sub_self]
    rw [← hπ, Ideal.mem_span_singleton] at hd
    obtain ⟨y, hy⟩ := hd
    exact ⟨b, hb, y, sub_eq_iff_eq_add'.mp hy⟩
  have hExpansion (n : ℕ) (x : S) : ∃ b ∈ A, ∃ y : S, x = b + π ^ n * y := by
    induction n generalizing x with
    | zero => exact ⟨0, A.zero_mem, x, by simp⟩
    | succ n ih =>
      obtain ⟨b, hb, y, hxy⟩ := hStep x
      obtain ⟨b', hb', y', hy⟩ := ih y
      refine ⟨b + π * b', A.add_mem hb (A.mul_mem hπA hb'), y', ?_⟩
      rw [hxy, hy, pow_succ]
      ring
  apply top_unique
  change (⊤ : Submodule R S) ≤ A.toSubmodule
  apply Submodule.le_of_le_smul_of_le_jacobson_bot Module.Finite.fg_top
    (IsLocalRing.maximalIdeal_le_jacobson (R := R) ⊥)
  intro x _
  obtain ⟨b, hb, y, hx⟩ := hExpansion e x
  rw [hx, hRel, mul_assoc, ← Algebra.smul_def]
  exact Submodule.add_mem_sup hb (Submodule.smul_mem_smul hπ₀ (Submodule.mem_top : c * y ∈ (⊤ : Submodule R S)))

/-- Prime-power Frobenius iterates generate the same algebra inside a finite field. -/
theorem adjoin_prime_power_eq_adjoin (R : Type u) [CommRing R]
    (K : Type v) [Field K] [Finite K] [Algebra R K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (x : K) (s : ℕ) :
    Algebra.adjoin R {x ^ (p ^ s)} = Algebra.adjoin R {x} := by
  let A := Algebra.adjoin R {x ^ (p ^ s)}
  have hx : x ^ (p ^ s) ∈ A := Algebra.subset_adjoin (Set.mem_singleton _)
  have hp (a b : K) (h : a ^ (p ^ s) = b ^ (p ^ s)) : a = b := by
    have hzero : (a - b) ^ (p ^ s) = 0 := by
      rw [sub_pow_char_pow_of_commute p s (Commute.all a b), h, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hzero)
  let : Finite A := Finite.of_injective _ Subtype.val_injective
  have hinj : Function.Injective (fun y : A => y ^ (p ^ s)) := by
    intro a b h
    apply Subtype.ext
    exact hp a.val b.val (congrArg Subtype.val h)
  obtain ⟨y, hy⟩ := Finite.surjective_of_injective hinj ⟨x ^ (p ^ s), hx⟩
  have hyx : y.val = x := hp y.val x (congrArg Subtype.val hy)
  have hxA : x ∈ A := by
    have hy := y.property
    rwa [hyx] at hy
  refine le_antisymm (Algebra.adjoin_le (Set.singleton_subset_iff.mpr ?_))
    (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hxA))
  exact (Algebra.adjoin R {x}).pow_mem (Algebra.subset_adjoin (Set.mem_singleton _)) _

/-- Integral generation from a uniformizer and a residue generator in a finite local algebra. -/
def CyclicInductionIntegralOrderGenerationStatement : Prop :=
  ∀ (R : Type u) [CommRing R] [IsLocalRing R]
    (S : Type v) [CommRing S] [IsLocalRing S] [Algebra R S] [Module.Finite R S]
    [Algebra R (ResidueField S)] [IsScalarTower R S (ResidueField S)]
    (π a : S), Ideal.span {π} = maximalIdeal S → Algebra.adjoin R {residue S a} = ⊤ →
    ∀ (π₀ : R), π₀ ∈ maximalIdeal R →
    ∀ (e : ℕ) (c : S), π ^ e = algebraMap R S π₀ * c →
      Algebra.adjoin R ({π, a} : Set S) = ⊤

theorem cyclicInductionIntegralOrderGeneration : CyclicInductionIntegralOrderGenerationStatement.{u, v} := by
  intro R _ _ S _ _ _ _ _ _ π a hπ ha π₀ hπ₀ e c hRel
  exact adjoin_uniformizer_residue_generator_eq_top R S π a hπ ha π₀ hπ₀ e c hRel

end Langlands.BaseChange
