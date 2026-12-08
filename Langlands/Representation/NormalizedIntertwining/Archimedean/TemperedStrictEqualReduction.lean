import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedNonvanishingReduction

/-! # The strict and equal cases of tempered nonvanishing -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

/-- Every regular value is nonzero when all real inversion differences are positive. -/
def TemperedStrictNonvanishing (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock S (π i)) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      (∀ ij ∈ permutationInversions B.length σ, 0 < (s ij.1 - s ij.2).re) →
        ∀ A, IsNormalizedValue S a σ π s A → A ≠ 0

/-- Every regular value is injective when all real inversion differences are zero. -/
def TemperedInjectivityOnEqualInversions (S : ParameterSystem F) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ IsTemperedBlock S (π i)) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      (∀ ij ∈ permutationInversions B.length σ, (s ij.1 - s ij.2).re = 0) →
        ∀ A, IsNormalizedValue S a σ π s A → Function.Injective A.1

private theorem inv_sort_inversions_strict {m : ℕ} (r : Fin m → ℝ)
    {i j : Fin m} (h : (i, j) ∈ permutationInversions m (Tuple.sort r)⁻¹) :
    r j < r i := by
  let ρ := Tuple.sort r
  obtain ⟨hij, hji⟩ := (mem_permutationInversions_iff _ _ _).mp h
  change ρ.symm j < ρ.symm i at hji
  have hsort := (Tuple.eq_sort_iff (f := r) (σ := ρ)).mp rfl
  have hle : r j ≤ r i := by
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hsort.1 hji.le
  refine lt_of_le_of_ne hle ?_
  intro he
  have htie := hsort.2 (ρ.symm j) (ρ.symm i) hji
    (by simpa only [Equiv.apply_symm_apply] using he)
  exact hij.not_gt (by simpa only [Equiv.apply_symm_apply] using htie)

private theorem rev_sort_inversions_equal {m : ℕ} (r : Fin m → ℝ) (hr : Antitone r)
    {i j : Fin m} (h : (i, j) ∈ permutationInversions m (Fin.revPerm * Tuple.sort r)) :
    r (Tuple.sort r i) = r (Tuple.sort r j) := by
  obtain ⟨hij, hji⟩ := (mem_permutationInversions_iff _ _ _).mp h
  change Fin.rev (Tuple.sort r j) < Fin.rev (Tuple.sort r i) at hji
  rw [Fin.rev_lt_rev] at hji
  exact le_antisymm (Tuple.monotone_sort r hij.le) (hr hji.le)

set_option maxHeartbeats 450000 in
/-- Sorting the real parts factors the longest permutation into one whose inversions are
strict and one whose inversions are equal. A nonzero strict value followed by an
injective equal-inversion value is nonzero. -/
theorem normalizedValue_revPerm_ne_zero_of_strict_and_equal
    {N : ℕ} {B : BlockShape N} {a : Fˣ} {π : Blocks F B}
    (hcoc : NormalizedCocycleFor F S) (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    (hhol : NormalizedHolomorphicOnReorderings S a π)
    (hstrict : ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      (∀ ij ∈ permutationInversions B.length σ, 0 < (s ij.1 - s ij.2).re) →
        ∀ A, IsNormalizedValue S a σ π s A → A ≠ 0)
    (hequal : ∀ (ρ σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
      (∀ ij ∈ permutationInversions B.length σ, (s ij.1 - s ij.2).re = 0) →
        ∀ A, IsNormalizedValue S a (B := permutedShape B ρ) σ
          (permutedBlocks ρ π) s A → Function.Injective A.1)
    (s : Fin B.length → ℂ) (hs : Antitone (fun i => (s i).re))
    (W) (hW : IsNormalizedValue S a Fin.revPerm π s W) : W ≠ 0 := by
  let ρ := Tuple.sort (fun i => (s i).re)
  let q := ρ⁻¹
  let v := (Fin.revPerm : Equiv.Perm (Fin B.length)) * ρ
  let πq := permutedBlocks q π
  let t := permutedParameter (B := B) q s
  have hq : ∀ ij ∈ permutationInversions B.length q, 0 < (s ij.1 - s ij.2).re := by
    intro ij hij
    rw [Complex.sub_re, sub_pos]
    exact inv_sort_inversions_strict (fun i => (s i).re) hij
  have hv : ∀ ij ∈ permutationInversions B.length v, (t ij.1 - t ij.2).re = 0 := by
    intro ij hij
    rw [Complex.sub_re, sub_eq_zero]
    change (s (ρ ij.1)).re = (s (ρ ij.2)).re
    exact rev_sort_inversions_equal (fun i => (s i).re) hs hij
  obtain ⟨P, hP, hPs⟩ := hhol 1 q s (fun ij hij => (hq ij hij).le)
  obtain ⟨Q, hQ, hQt⟩ := hhol q v t
    (fun ij hij => (hv ij hij).ge)
  have hA : IsNormalizedValue S a (B := B) q π s (P.value s) := ⟨P, hP, hPs, rfl⟩
  have hD : IsNormalizedValue S a (B := permutedShape B q) v πq t (Q.value t) :=
    ⟨Q, hQ, hQt, rfl⟩
  have hA₀ := hstrict q s hq (P.value s) hA
  have hDinj := hequal q v t hv (Q.value t) hD
  have hprod : v * q = Fin.revPerm := by simp [v, q, mul_assoc]
  suffices h : ∀ ω : Equiv.Perm (Fin B.length), ω = v * q →
      ∀ U, IsNormalizedValue S a (B := B) ω π s U → U ≠ 0 from h _ hprod.symm W hW
  rintro ω rfl U hU rfl
  have H := normalizedValue_comp (B := B) hcoc hπ q v s hA hD hU
  apply hA₀
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change (P.value s).1 x = 0
  apply hDinj
  have hx := LinearMap.congr_fun H x
  change 0 = (Q.value t).1 ((P.value s).1 x) at hx
  exact hx.symm.trans (map_zero (Q.value t).1).symm

/-- Closed-cone holomorphy, the cocycle, strict nonvanishing and equal-inversion injectivity
imply the tempered holomorphy and nonvanishing assertion. -/
theorem temperedHolomorphyFor_of_strict_and_equal
    (hcoc : NormalizedCocycleFor F S) (hhol : TemperedHolomorphyOnClosedCone S)
    (hstrict : TemperedStrictNonvanishing S)
    (hequal : TemperedInjectivityOnEqualInversions S) : TemperedHolomorphyFor F S := by
  apply temperedHolomorphyFor_of_longest hcoc hhol
  intro a N B π hπ
  exact normalizedValue_revPerm_ne_zero_of_strict_and_equal hcoc (fun i => (hπ i).1)
    (fun ρ => hhol a N (permutedShape B ρ) (permutedBlocks ρ π) (fun i => hπ (ρ⁻¹ i)))
    (hstrict a N B π hπ)
    (fun ρ => hequal a N (permutedShape B ρ) (permutedBlocks ρ π) (fun i => hπ (ρ⁻¹ i)))

end Langlands.NormalizedIntertwining.Archimedean
