import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointQuotientImage
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteInversionHolomorphy

/-! # Nonvanishing of regular normalized discrete-series values -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean
open private holomorphic_iff_exists_value isNormalizedValue_zero_permuted_of_eq_one from
  Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedNonvanishingReduction
open private complex_normalizedValue_revPerm_ne_zero_discrete from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointQuotientImage

attribute [local instance 100] LieRing.ofAssociativeRing

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

/-- Every regular normalized value on irreducible discrete-series inducing blocks is nonzero. -/
def DiscreteSeriesNormalizedNonvanishingFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ) A,
      IsNormalizedValue S a σ π s A → A ≠ 0

set_option maxHeartbeats 1300000 in
private theorem discreteSeriesNormalizedNonvanishingFor_of_longest
    (hC : DiscreteSeriesNormalizedCocycleFor F S)
    (hHol : DiscreteSeriesInversionHolomorphyFor F S (Set.Ioi (-1)))
    (hLong : ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
      (∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x) →
      ∀ (s : Fin B.length → ℂ), Antitone (fun i => (s i).re) →
      ∀ A, IsNormalizedValue S a Fin.revPerm π s A → A ≠ 0) :
    DiscreteSeriesNormalizedNonvanishingFor F S := by
  intro a N B π hπ σ s A hA hzero
  subst A
  let τ := Tuple.sort (fun i => -(s i).re)
  let π₀ := permutedBlocks τ⁻¹ π
  let t := permutedParameter (B := B) τ⁻¹ s
  let ν := (Fin.revPerm : Equiv.Perm (Fin B.length)) * (σ * τ)⁻¹
  have ht : Antitone (fun i => (t i).re) := by
    intro i j hij
    exact neg_le_neg_iff.mp (Tuple.monotone_sort (fun i => -(s i).re) hij)
  have hπ₀ i := hπ ((τ⁻¹)⁻¹ i)
  have hhol : NormalizedHolomorphicOnReorderings S a π := fun ρ ω v hv =>
    hHol a N (permutedShape B ρ) (permutedBlocks ρ π) (fun i => hπ (ρ⁻¹ i)) ω v
      fun ij hij => lt_of_lt_of_le (by norm_num) (hv ij hij)
  have hpos (ω : Equiv.Perm (Fin B.length)) (ij) (hij : ij ∈ permutationInversions B.length ω) :
      0 ≤ (t ij.1 - t ij.2).re := by
    rw [Complex.sub_re, sub_nonneg]
    exact ht ((mem_permutationInversions_iff _ _ _).mp hij).1.le
  have hNν := hhol ((σ * τ) * τ⁻¹) ν
    (permutedParameter (B := permutedShape B τ⁻¹) (σ * τ) t) (fun ij hij => by
      have hinv := ((mem_permutationInversions_iff _ _ _).mp hij).2
      change Fin.rev ((σ * τ)⁻¹ ij.2) < Fin.rev ((σ * τ)⁻¹ ij.1) at hinv
      rw [Fin.rev_lt_rev] at hinv
      rw [Complex.sub_re, sub_nonneg]
      exact ht hinv.le)
  obtain ⟨C, hCval⟩ := (holomorphic_iff_exists_value (B := permutedShape B τ⁻¹) τ t).mp
    (hhol τ⁻¹ τ t (hpos τ))
  obtain ⟨D, hD⟩ := (holomorphic_iff_exists_value (B := permutedShape B τ⁻¹) (σ * τ) t).mp
    (hhol τ⁻¹ (σ * τ) t (hpos (σ * τ)))
  obtain ⟨E, hE⟩ := (holomorphic_iff_exists_value
    (B := permutedShape (permutedShape B τ⁻¹) (σ * τ)) ν _).mp hNν
  obtain ⟨W, hW⟩ := (holomorphic_iff_exists_value (B := permutedShape B τ⁻¹) Fin.revPerm t).mp
    (hhol τ⁻¹ Fin.revPerm t (hpos Fin.revPerm))
  have hzeroσ : IsNormalizedValue S a (B := permutedShape (permutedShape B τ⁻¹) τ) σ
      (permutedBlocks (B := permutedShape B τ⁻¹) τ π₀)
      (permutedParameter (B := permutedShape B τ⁻¹) τ t) 0 :=
    isNormalizedValue_zero_permuted_of_eq_one (B := B) σ (τ * τ⁻¹) s (mul_inv_cancel τ) hA
  have hD₀ : D = 0 := by
    apply Subtype.ext
    have he := normalizedValue_compAt (hC a N (permutedShape B τ⁻¹) π₀ hπ₀ τ σ)
      t hCval hzeroσ hD
    exact he.trans (LinearMap.zero_comp C.1)
  have hprod : ν * (σ * τ) = Fin.revPerm := by simp [ν, mul_assoc]
  have hW₀ : W = 0 := by
    subst D
    apply Subtype.ext
    suffices h : ∀ ω : Equiv.Perm (Fin B.length), ω = ν * (σ * τ) →
        ∀ U, IsNormalizedValue S a (B := permutedShape B τ⁻¹) ω π₀ t U → U.1 = 0
      from h _ hprod.symm W hW
    rintro ω rfl U hU
    have he := normalizedValue_compAt
      (hC a N (permutedShape B τ⁻¹) π₀ hπ₀ (σ * τ) ν) t hD hE hU
    exact he.trans (LinearMap.comp_zero (M := inducedKFinite π₀ t) E.1)
  exact hLong a N (permutedShape B τ⁻¹) π₀ hπ₀ t ht W hW hW₀

private theorem real_normalizedValue_revPerm_ne_zero_discrete (a : ℝˣ) (N : ℕ) (B : BlockShape N)
    (π : Blocks ℝ B)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock realParameterSystem (π i) x)
    (s : Fin B.length → ℂ) (hs : Antitone (fun i => (s i).re))
    (A) (hA : IsNormalizedValue realParameterSystem a Fin.revPerm π s A) : A ≠ 0 := by
  let S := realParameterSystem
  let hhol := realDiscreteSeriesClosedConeHolomorphy a N B π hπ
  refine normalizedValue_revPerm_ne_zero_of_strict_and_equalAt
    (realDiscreteSeriesNormalizedCocycle a N B π hπ) hhol
    (realDiscreteStrictNonvanishing a N B π hπ) ?_ s hs A hA
  intro ρ σ u hu W hW
  let π' := permutedBlocks ρ π
  have hπ' i := hπ (ρ⁻¹ i)
  have hparams : ∃ ds, IsBlockParameters S π' ds := by
    choose x d hd _ _ using fun i => (hπ' i).2
    exact ⟨fun i => [d i], hd⟩
  exact normalizedValue_injective_of_equalInversionsAt (π := π') σ
    (realDiscreteSeriesNormalizedCocycle a N _ π' hπ' σ σ⁻¹)
    hparams (fun (η : Equiv.Perm (Fin B.length)) => hhol (η * ρ)) u hu W hW

/-- Regular normalized values on discrete inducing blocks are nonzero over both fields. -/
def DiscreteSeriesNormalizedNonvanishingStatement : Prop :=
  DiscreteSeriesNormalizedNonvanishingFor ℝ realParameterSystem ∧
    DiscreteSeriesNormalizedNonvanishingFor ℂ complexParameterSystem

theorem discreteSeriesNormalizedNonvanishing : DiscreteSeriesNormalizedNonvanishingStatement :=
  ⟨discreteSeriesNormalizedNonvanishingFor_of_longest realDiscreteSeriesNormalizedCocycle
      realDiscreteInversionHolomorphy real_normalizedValue_revPerm_ne_zero_discrete,
    discreteSeriesNormalizedNonvanishingFor_of_longest ComplexAdjacent.discreteSeriesNormalizedCocycle_complex
      discreteSeriesInversionHalfPlane.1 (fun a _ _ => complex_normalizedValue_revPerm_ne_zero_discrete a)⟩

end Langlands.NormalizedIntertwining.Archimedean
