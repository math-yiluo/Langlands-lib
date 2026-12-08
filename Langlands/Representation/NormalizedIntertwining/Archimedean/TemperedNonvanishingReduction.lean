import Langlands.Representation.NormalizedIntertwining.Archimedean.Cocycle
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedHolomorphy
import Mathlib.Data.Fin.Tuple.Sort

/-! # Nonvanishing of normalized operators from the longest permutation

The permutation and value calculus in the longest-element argument of
Mœglin–Waldspurger (1989), §I.1 (2), pp. 608–609.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

/-- The holomorphy assertion for tempered blocks on the closed inversion cone. -/
def TemperedHolomorphyOnClosedCone (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock S (π i)) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      (∀ ij ∈ permutationInversions B.length σ, 0 ≤ (s ij.1 - s ij.2).re) →
        IsNormalizedHolomorphicAt S a σ π s

variable {N : ℕ} {B : BlockShape N} {π : Blocks F B} {a : Fˣ}

/-- Holomorphy on the closed inversion cone for each reordering of the given blocks. -/
def NormalizedHolomorphicOnReorderings (S : ParameterSystem F) (a : Fˣ)
    (π : Blocks F B) : Prop :=
  ∀ (ρ σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
    (∀ ij ∈ permutationInversions B.length σ, 0 ≤ (s ij.1 - s ij.2).re) →
      IsNormalizedHolomorphicAt S a (B := permutedShape B ρ) σ (permutedBlocks ρ π) s

set_option backward.isDefEq.respectTransparency false in
/-- The cleared meromorphic cocycle gives composition of values wherever all three families
are regular. -/
theorem normalizedValue_comp (hcoc : NormalizedCocycleFor F S)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) (σ τ : Equiv.Perm (Fin B.length))
    (s : Fin B.length → ℂ)
    {A : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)}
    {D : InducedMap (permutedBlocks σ π) (permutedParameter σ s)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π))
      (permutedParameter (B := permutedShape B σ) τ (permutedParameter σ s))}
    {E : InducedMap π s (permutedBlocks (τ * σ) π) (permutedParameter (τ * σ) s)}
    (hA : IsNormalizedValue S a σ π s A)
    (hD : IsNormalizedValue S a (B := permutedShape B σ) τ (permutedBlocks σ π)
      (permutedParameter σ s) D)
    (hE : IsNormalizedValue S a (τ * σ) π s E) :
    E.1 = D.1.comp A.1 := by
  symm
  obtain ⟨P, hP, hPs, rfl⟩ := hA
  obtain ⟨Q, hQ, hQs, rfl⟩ := hD
  obtain ⟨R, hR, hRs, rfl⟩ := hE
  have h := hcoc a N B π hπ σ τ P Q R hP hQ hR s
  let d := P.den s * Q.den (permutedParameter σ s)
  have hd : d ≠ 0 := mul_ne_zero hPs hQs
  change ((Q.den (permutedParameter σ s))⁻¹ • (Q.num (permutedParameter σ s)).1).comp
    ((P.den s)⁻¹ • (P.num s).1) = (R.den s)⁻¹ • (R.num s).1
  rw [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul, ← mul_inv, mul_comm (Q.den _)]
  change d⁻¹ • _ = _
  apply (smul_right_injective _ hRs)
  change R.den s • (d⁻¹ • ((Q.num (permutedParameter σ s)).1.comp (P.num s).1)) =
    R.den s • ((R.den s)⁻¹ • (R.num s).1)
  rw [smul_comm (R.den s) d⁻¹, h]
  change d⁻¹ • (d • (R.num s).1) = R.den s • ((R.den s)⁻¹ • (R.num s).1)
  rw [inv_smul_smul₀ hd, smul_inv_smul₀ hRs]

private theorem holomorphic_iff_exists_value (σ : Equiv.Perm (Fin B.length))
    (s : Fin B.length → ℂ) :
    IsNormalizedHolomorphicAt S a σ π s ↔ ∃ A, IsNormalizedValue S a σ π s A := by
  constructor
  · rintro ⟨P, hP, hs⟩
    exact ⟨P.value s, P, hP, hs, rfl⟩
  · rintro ⟨_, P, hP, hs, _⟩
    exact ⟨P, hP, hs⟩

private theorem isNormalizedValue_zero_permuted_of_eq_one
    (σ δ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ) (hδ : δ = 1)
    (h : IsNormalizedValue S a σ π s 0) :
    IsNormalizedValue S a (B := permutedShape B δ) σ (permutedBlocks δ π)
      (permutedParameter δ s) 0 := by
  subst δ
  exact h

set_option maxHeartbeats 450000 in
/-- Nonvanishing follows from the longest permutation at parameters with weakly decreasing
real parts. The hypotheses on holomorphy and the longest permutation concern only
reorderings of the given blocks. -/
theorem normalizedValue_ne_zero_of_longest (hcoc : NormalizedCocycleFor F S)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    (hhol : NormalizedHolomorphicOnReorderings S a π)
    (hlong : ∀ (ρ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      Antitone (fun i => (s i).re) →
        ∀ A, IsNormalizedValue S a (B := permutedShape B ρ) Fin.revPerm
          (permutedBlocks ρ π) s A → A ≠ 0)
    (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ)
    (A) (hA : IsNormalizedValue S a σ π s A) : A ≠ 0 := by
  intro hzero
  subst A
  let τ := Tuple.sort (fun i => -(s i).re)
  let π₀ := permutedBlocks τ⁻¹ π
  let t := permutedParameter (B := B) τ⁻¹ s
  let ν := (Fin.revPerm : Equiv.Perm (Fin B.length)) * (σ * τ)⁻¹
  have ht : Antitone (fun i => (t i).re) := by
    intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -(s i).re) hij)
  have hπ₀ : ∀ i, (π₀ i).IsIrreducibleAdmissible := fun i => hπ (τ i)
  have hNτ := hhol τ⁻¹ τ t
    (fun ij hij => by
      rw [Complex.sub_re, sub_nonneg]
      exact ht ((mem_permutationInversions_iff _ _ _).mp hij).1.le)
  have hNν := hhol ((σ * τ) * τ⁻¹) ν
    (permutedParameter (B := permutedShape B τ⁻¹) (σ * τ) t) (fun ij hij => by
      have hinv := ((mem_permutationInversions_iff _ _ _).mp hij).2
      change Fin.rev ((σ * τ)⁻¹ ij.2) < Fin.rev ((σ * τ)⁻¹ ij.1) at hinv
      rw [Fin.rev_lt_rev] at hinv
      rw [Complex.sub_re, sub_nonneg]
      exact ht hinv.le)
  have hNστ := hhol τ⁻¹ (σ * τ) t
    (fun ij hij => by
      rw [Complex.sub_re, sub_nonneg]
      exact ht ((mem_permutationInversions_iff _ _ _).mp hij).1.le)
  have hNw := hhol τ⁻¹ Fin.revPerm t
    (fun ij hij => by
      rw [Complex.sub_re, sub_nonneg]
      exact ht ((mem_permutationInversions_iff _ _ _).mp hij).1.le)
  obtain ⟨C, hC⟩ := (holomorphic_iff_exists_value (B := permutedShape B τ⁻¹) τ t).mp hNτ
  obtain ⟨D, hD⟩ := (holomorphic_iff_exists_value (B := permutedShape B τ⁻¹) (σ * τ) t).mp hNστ
  obtain ⟨E, hE⟩ := (holomorphic_iff_exists_value
    (B := permutedShape (permutedShape B τ⁻¹) (σ * τ)) ν _).mp hNν
  obtain ⟨W, hW⟩ := (holomorphic_iff_exists_value (B := permutedShape B τ⁻¹) Fin.revPerm t).mp hNw
  have hzeroσ : IsNormalizedValue S a (B := permutedShape (permutedShape B τ⁻¹) τ) σ
      (permutedBlocks (B := permutedShape B τ⁻¹) τ π₀)
      (permutedParameter (B := permutedShape B τ⁻¹) τ t) 0 := by
    change IsNormalizedValue S a (B := permutedShape B (τ * τ⁻¹)) σ
      (permutedBlocks (τ * τ⁻¹) π) (permutedParameter (B := B) (τ * τ⁻¹) s) 0
    exact isNormalizedValue_zero_permuted_of_eq_one (B := B) σ (τ * τ⁻¹) s
      (mul_inv_cancel τ) hA
  have hD₀ : D = 0 := by
    apply Subtype.ext
    have H := normalizedValue_comp (B := permutedShape B τ⁻¹) hcoc hπ₀ τ σ t hC hzeroσ hD
    exact H.trans (LinearMap.zero_comp C.1)
  have hprod : ν * (σ * τ) = Fin.revPerm := by simp [ν, mul_assoc]
  have hW₀ : W = 0 := by
    subst D
    apply Subtype.ext
    suffices h : ∀ ω : Equiv.Perm (Fin B.length), ω = ν * (σ * τ) →
        ∀ U, IsNormalizedValue S a (B := permutedShape B τ⁻¹) ω π₀ t U → U.1 = 0
      from h _ hprod.symm W hW
    rintro ω rfl U hU
    have H := normalizedValue_comp (B := permutedShape B τ⁻¹) hcoc hπ₀ (σ * τ) ν t hD hE hU
    exact H.trans (LinearMap.comp_zero (M := inducedKFinite π₀ t) E.1)
  exact hlong τ⁻¹ t ht W hW hW₀

/-- On the closed inversion cone, nonvanishing reduces to the longest permutation at
parameters with weakly decreasing real parts. -/
theorem temperedHolomorphyFor_of_longest (hcoc : NormalizedCocycleFor F S)
    (hhol : TemperedHolomorphyOnClosedCone S)
    (hlong : ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
      (∀ i, (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock S (π i)) →
      ∀ s : Fin B.length → ℂ, Antitone (fun i => (s i).re) →
        ∀ A, IsNormalizedValue S a Fin.revPerm π s A → A ≠ 0) :
    TemperedHolomorphyFor F S := by
  intro a N B π hπ σ s hs
  refine ⟨hhol a N B π hπ σ s hs, ?_⟩
  exact normalizedValue_ne_zero_of_longest hcoc (fun i => (hπ i).1)
    (fun ρ => hhol a N (permutedShape B ρ) (permutedBlocks ρ π) (fun i => hπ (ρ⁻¹ i)))
    (fun ρ => hlong a N (permutedShape B ρ) (permutedBlocks ρ π) (fun i => hπ (ρ⁻¹ i)))
    σ s

end Langlands.NormalizedIntertwining.Archimedean
