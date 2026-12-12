import Langlands.Representation.NormalizedIntertwining.Archimedean.RealLatticeUpperSingleton

/-! # Endpoint and weight bounds for the real segment translation -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open private lowerEndpoint upperEndpoint from
  Langlands.Representation.NormalizedIntertwining.Archimedean.CenteredSegmentPairInduction
open private twice_discreteParameter_int lowerGap_onLattice from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealLatticeUpperSingleton

attribute [local instance 100] LieRing.ofAssociativeRing

/-- In the upper lattice band, the endpoint difference is no greater than the
absolute difference of the discrete parameters. -/
def RealLatticeUpperEndpointsBoundStatement : Prop :=
  ∀ (n k : Fin 2 → ℕ) (δ : ∀ i, Block ℝ (n i + 1)) (x : Fin 2 → ℂ) (t : Fin 2 → ℝ),
    (∀ i, IsDiscreteSeriesBlock realParameterSystem (δ i) (t i)) →
    ¬ RealCenteredPairOffLattice k x t →
    let g := upperEndpoint k x 1 - upperEndpoint k x 0
    (g = 0 ∨ g = 1 / 2) → g ≤ |t 0 - t 1|

theorem realLatticeUpperEndpointsBound : RealLatticeUpperEndpointsBoundStatement := by
  intro n k δ x t hδ hLat g hgap
  rcases hgap with hzero | hhalf
  · rw [hzero]
    exact abs_nonneg _
  obtain ⟨m, hm⟩ := twice_discreteParameter_int (hδ 0)
  obtain ⟨m', hm'⟩ := twice_discreteParameter_int (hδ 1)
  have ht : ∃ q : ℤ, 2 * (t 0 + t 1) = q := ⟨m + m', by push_cast; linarith⟩
  obtain ⟨z, hz⟩ := lowerGap_onLattice ht hLat
  have hne : m ≠ m' := by
    intro heq
    have hEqT : t 0 = t 1 := by rw [heq] at hm; linarith
    let M : ℤ := z + (k 1 : ℤ) - (k 0 : ℤ) + m
    have hEq : (M : ℝ) = 1 / 2 := by
      dsimp only [M]
      push_cast
      change upperEndpoint k x 1 - upperEndpoint k x 0 = 1 / 2 at hhalf
      simp only [lowerEndpoint, upperEndpoint] at hz hhalf
      linarith
    have h₀ : (0 : ℤ) < M := by exact_mod_cast (show (0 : ℝ) < (M : ℝ) by linarith)
    have h₁ : M < 1 := by exact_mod_cast (show (M : ℝ) < 1 by linarith)
    omega
  have hpos : (0 : ℤ) < |m - m'| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have habs : (1 : ℝ) ≤ |(m : ℝ) - (m' : ℝ)| := by
    have hInt : (1 : ℤ) ≤ |m - m'| := by omega
    exact_mod_cast hInt
  rw [← hm, ← hm', ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at habs
  linarith

private noncomputable def exteriorOccurrences {n m : ℕ} (S : Fin m → Finset (Fin n)) (i : Fin n) : ℝ :=
  ∑ j, if i ∈ S j then 1 else 0

private theorem exteriorOccurrences_bounds {n m : ℕ} (S : Fin m → Finset (Fin n)) (i : Fin n) :
    0 ≤ exteriorOccurrences S i ∧ exteriorOccurrences S i ≤ m := by
  refine ⟨Finset.sum_nonneg (fun _ _ => by split <;> norm_num), ?_⟩
  have h : (∑ j, if i ∈ S j then (1 : ℝ) else 0) ≤ ∑ _ : Fin m, (1 : ℝ) :=
    Finset.sum_le_sum fun _ _ => by split <;> norm_num
  simpa [exteriorOccurrences] using h

private theorem sum_exteriorOccurrences {n m p : ℕ} (S : Fin m → Finset (Fin n))
    (hS : ∀ j, (S j).card = p) : ∑ i, exteriorOccurrences S i = (m : ℝ) * p := by
  unfold exteriorOccurrences
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_mem, hS, nsmul_eq_mul]

/-- Diagonal weight coordinates for a tensor of exterior basis vectors and
the corresponding dual exterior basis vectors. -/
noncomputable def exteriorTranslationWeight {n m : ℕ} (S T : Fin m → Finset (Fin n)) (i : Fin n) : ℝ :=
  exteriorOccurrences S i - exteriorOccurrences T i

/-- Bounds on the weights of exterior tensor monomials used in the real
translation argument. Each basis vector and each dual basis vector is
indexed by a subset of cardinality `p`. -/
def RealExteriorTranslationWeightBoundsStatement : Prop :=
  ∀ (n m p : ℕ) (S T : Fin m → Finset (Fin n)),
    (∀ j, (S j).card = p) → (∀ j, (T j).card = p) →
    (∀ i, -(m : ℝ) ≤ exteriorTranslationWeight S T i ∧ exteriorTranslationWeight S T i ≤ m) ∧
      (∑ i, exteriorTranslationWeight S T i) = 0 ∧
      (∑ i, max 0 (-exteriorTranslationWeight S T i)) ≤ (m : ℝ) * p

theorem realExteriorTranslationWeightBounds : RealExteriorTranslationWeightBoundsStatement := by
  intro n m p S T hS hT
  have hs := sum_exteriorOccurrences S hS
  have ht := sum_exteriorOccurrences T hT
  refine ⟨?_, ?_, ?_⟩
  · intro i
    obtain ⟨hs₀, hs₁⟩ := exteriorOccurrences_bounds S i
    obtain ⟨ht₀, ht₁⟩ := exteriorOccurrences_bounds T i
    unfold exteriorTranslationWeight
    constructor <;> linarith
  · rw [show (∑ i, exteriorTranslationWeight S T i) =
        ∑ i, (exteriorOccurrences S i - exteriorOccurrences T i) from rfl, Finset.sum_sub_distrib, hs, ht, sub_self]
  · rw [← ht]
    apply Finset.sum_le_sum
    intro i _
    have hs₀ := (exteriorOccurrences_bounds S i).1
    have ht₀ := (exteriorOccurrences_bounds T i).1
    unfold exteriorTranslationWeight
    exact max_le ht₀ (by linarith)

end Langlands.NormalizedIntertwining.Archimedean
