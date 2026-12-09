import Langlands.Covering.KazhdanPatterson.KPAdelicSphericalIntertwiningFactors
import Langlands.Covering.KazhdanPatterson.KPSphericalComplement

/-! # Partial Euler quotients for the longest permutation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global
open scoped NNReal

universe u

variable {K : Type u} [Field K] [NumberField K] {n r : ℕ}

local notation "roots₊" r =>
  (Finset.univ.filter (fun p : Fin r × Fin r => Prod.fst p < Prod.snd p))

private def rootArgument (n : ℕ) (ν : Fin r → ℂ) (p : Fin r × Fin r) : ℂ :=
  n * (ν p.1 - ν p.2)

/-- The product over positive roots of partial spherical Hecke quotients, with the finite
places in `S` omitted. -/
def kpPartialLongSphericalFactor (χ : Fin r → Fin r → HeckeCharacter K)
    (S : Finset (FinitePlace K)) (ν : Fin r → ℂ) : ℂ :=
  ∏ p ∈ roots₊ r, kpPartialSphericalFactor (χ p.1 p.2) S (rootArgument n ν p)

/-- In a common right half-plane for the root parameters, the product over the finite places
outside `S` converges to the partial long spherical factor. -/
theorem exists_hasProd_kpFinitePlaceLongSphericalFactor {m : ℕ}
    (χ : Fin (m + 1) → Fin (m + 1) → HeckeCharacter K) :
    ∃ B : ℝ, ∀ (S : Finset (FinitePlace K)) (ν : Fin (m + 1) → ℂ),
      (∀ i j, i < j → B < ((n : ℂ) * (ν i - ν j)).re) →
      HasProd (fun v : {v : FinitePlace K // v ∉ S} =>
        kpFinitePlaceLongSphericalFactor (n := n) v.1 χ ν)
        (kpPartialLongSphericalFactor (n := n) χ S ν) ∧
      kpPartialLongSphericalFactor (n := n) χ S ν ≠ 0 := by
  classical
  let R := roots₊ (m + 1)
  have hroot (p : Fin (m + 1) × Fin (m + 1)) :=
    exists_hasProd_kpPartialSphericalFactor (χ p.1 p.2)
  choose b hb using hroot
  obtain ⟨B, hB⟩ := (Set.finite_range b).bddAbove
  refine ⟨B, ?_⟩
  intro S ν hν
  have hp (p : Fin (m + 1) × Fin (m + 1)) (h : p ∈ R) :=
    hb p S (rootArgument n ν p)
      ((hB ⟨p, rfl⟩).trans_lt (hν p.1 p.2 (Finset.mem_filter.mp h).2))
  refine ⟨?_, Finset.prod_ne_zero_iff.mpr fun p hp' => (hp p hp').2⟩
  exact (hasProd_prod (s := R) (fun p hp' => (hp p hp').1)).congr_fun fun v =>
    Finset.prod_congr rfl fun p _ =>
      kpFiniteSphericalRootFactor_heckeComponent v.1
        (χ p.1 p.2 * HeckeCharacter.normPower K (rootArgument n ν p))

/-- For norm powers the complementary factor for the long spherical quotient is holomorphic
and nonzero where all twisted real exponents are positive. Multiplying by the product of the
completed denominators recovers the completed numerator times this factor in a common right
half-plane. -/
theorem exists_kpPartialLongSphericalFactor_completion_of_eq_full_pow
    (χ : Fin r → Fin r → HeckeCharacter K) (Λ : Fin r → Fin r → ℂ → ℂ)
    (hΛ : ∀ i j, i < j → (χ i j).IsCompletedLFunction (Λ i j)) (k : Fin r → Fin r → ℕ)
    (hχ : ∀ i j, i < j → ∀ x : Ideles K, ((χ i j).onIdeles x : ℂ) =
      (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ) : ℂ) ^ k i j) :
    ∃ (C : Finset (FinitePlace K) → (Fin r → ℂ) → ℂ) (B : ℝ),
      let Ω := {ν : Fin r → ℂ | ∀ i j, i < j → 0 < (k i j : ℝ) + (rootArgument n ν (i, j)).re}
      (∀ S, DifferentiableOn ℂ (C S) Ω) ∧
      (∀ S ν, ν ∈ Ω → C S ν ≠ 0) ∧
      ∀ S ν, (∀ i j, i < j → B < (rootArgument n ν (i, j)).re) →
        (∏ p ∈ roots₊ r, Λ p.1 p.2 (rootArgument n ν p)) ≠ 0 ∧
        (∏ p ∈ roots₊ r, Λ p.1 p.2 (1 + rootArgument n ν p)) *
          kpPartialLongSphericalFactor (n := n) χ S ν =
        (∏ p ∈ roots₊ r, Λ p.1 p.2 (rootArgument n ν p)) * C S ν := by
  classical
  let R := roots₊ r
  have hij (p : R) : p.val.1 < p.val.2 := (Finset.mem_filter.mp p.property).2
  have hroot (p : R) := exists_kpPartialSphericalFactor_completion_of_eq_full_pow
    (hΛ p.val.1 p.val.2 (hij p)) (hχ p.val.1 p.val.2 (hij p))
  choose C b hC hCne hcross using hroot
  obtain ⟨B, hB⟩ := (Set.finite_range b).bddAbove
  let s (p : R) (ν : Fin r → ℂ) := rootArgument n ν p.val
  let Ω := {η : Fin r → ℂ | ∀ i j, i < j → 0 < (k i j : ℝ) + (rootArgument n η (i, j)).re}
  refine ⟨fun S ν => ∏ p : R, C p S (s p ν), B, ?_, ?_, ?_⟩
  · intro S ν hν
    have hd (p : R) : DifferentiableWithinAt ℂ (fun η => C p S (s p η)) Ω ν := by
      have hs : Differentiable ℂ (s p) := by
        dsimp only [s, rootArgument]
        fun_prop
      have hm : Set.MapsTo (s p) Ω {z | 0 < (k p.val.1 p.val.2 : ℝ) + z.re} :=
        fun η hη => hη p.val.1 p.val.2 (hij p)
      exact (hC p S).comp hs.differentiableOn hm ν hν
    exact (HasFDerivWithinAt.finsetProd (u := Finset.univ)
      (fun p _ => (hd p).hasFDerivWithinAt)).differentiableWithinAt
  · intro S ν hν
    exact Finset.prod_ne_zero_iff.mpr fun p _ => hCne p S (s p ν) (hν p.val.1 p.val.2 (hij p))
  · intro S ν hν
    have hp (p : R) := hcross p S (s p ν)
      ((hB ⟨p, rfl⟩).trans_lt (hν p.val.1 p.val.2 (hij p)))
    refine ⟨?_, ?_⟩
    · rw [← Finset.prod_coe_sort R (fun p => Λ p.1 p.2 (rootArgument n ν p))]
      exact Finset.prod_ne_zero_iff.mpr fun p _ => (hp p).1
    · have heq :
          (∏ p : R, Λ p.val.1 p.val.2 (1 + s p ν)) *
            (∏ p : R, kpPartialSphericalFactor (χ p.val.1 p.val.2) S (s p ν)) =
          (∏ p : R, Λ p.val.1 p.val.2 (s p ν)) * (∏ p : R, C p S (s p ν)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun p _ => by
          rw [add_comm 1 (s p ν)]
          exact (hp p).2
      rw [kpPartialLongSphericalFactor,
        ← Finset.prod_coe_sort R (fun p => Λ p.1 p.2 (1 + rootArgument n ν p)),
        ← Finset.prod_coe_sort R (fun p => kpPartialSphericalFactor (χ p.1 p.2) S (rootArgument n ν p)),
        ← Finset.prod_coe_sort R (fun p => Λ p.1 p.2 (rootArgument n ν p))]
      exact heq

end Langlands.KazhdanPatterson
