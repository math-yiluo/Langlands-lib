import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexAdjacentContinuation
import Langlands.Representation.NormalizedIntertwining.Archimedean.RestrictedValueUniqueness

/-! # Normalized adjacent swaps on complex pair slices -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean.ComplexAdjacent

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
  Langlands.Analysis.SeveralComplex BlockShape

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

variable {n : ℕ} (p : ℕ) (hp : p + 2 ≤ n)

local notation "pos₂" => ComplexBlock.pos p hp
local notation "E" => ComplexBlock.block p hp
local notation "sw" => Equiv.swap (pos₂ 0) (pos₂ 1)
local notation "τ" => Equiv.swap (0 : Fin 2) 1
local notation "S₂" => pairParameter p hp
local notation "S" => complexParameterSystem

/-- The two pair parameters can vary freely. -/
theorem pairParameter_surjective : Function.Surjective (S₂ : (Fin n → ℂ) → Fin 2 → ℂ) := by
  intro t
  refine ⟨fun i => (if i = pos₂ 0 then t 0 else t 1) - ComplexBlock.shift n p, ?_⟩
  funext i
  have hne : pos₂ 1 ≠ pos₂ 0 := fun h =>
    (by decide : (1 : Fin 2) ≠ 0) (ComplexBlock.pos_injective p hp h)
  rcases ComplexBlock.fin_two_cases i with rfl | rfl <;> simp [pairParameter, hne]

/-- The ambient and pair normalizing factors use the same block parameters and exponent difference. -/
theorem pair_normalizingFactors (a : ℂˣ) (ds : Fin n → List complexParameterSystem.Param) (s : Fin n → ℂ) :
    normalizingNumerator S sw ds s = normalizingNumerator S τ (ds ∘ pos₂) (S₂ s) ∧
      normalizingDenominator S sw ds a s = normalizingDenominator S τ (ds ∘ pos₂) a (S₂ s) := by
  have hn := permutationInversions_adjacentSwap (ComplexBlock.hj_pos p hp).symm
  have h₂ := permutationInversions_adjacentSwap (i := (0 : Fin 2)) (j := 1) rfl
  constructor
  · simp only [normalizingNumerator, hn, h₂, Finset.prod_singleton, Function.comp_apply,
      add_sub_assoc, pairParameter_sub]
  · simp only [normalizingDenominator, hn, h₂, Finset.prod_singleton, Function.comp_apply,
      pairParameter_sub]

private theorem clear_normalizingFactors {a u v c p q x y x₀ y₀ : ℂ}
    (ha : a ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hx : (a * u) * x = (p * c) * x₀) (hy : (a * v) * y = (q * c) * y₀)
    (hxy : v * x₀ = u * y₀) : q * x = p * y := by
  apply mul_left_cancel₀ (mul_ne_zero ha (mul_ne_zero hu hv))
  linear_combination q * v * hx - p * u * hy + p * q * c * hxy

variable {π : Blocks ℂ (singletons n)} (d : Fin n → ComplexCharacterData)
  (hχ : ∀ i (v : (π i).KFinite) g, v.val g = (complexSingletonChar d i g : ℂ) * v.val 1)
  (hmem : ∀ i, (fun g => (complexSingletonChar d i g : ℂ)) ∈ (π i).space)

local notation "π₂" => pairBlocks p hp π

variable (P : SingletonSwapPresentation (ComplexBlock.pos p hp 0) (ComplexBlock.pos p hp 1) π)
  (Q : SingletonSwapPresentation (0 : Fin 2) 1 (pairBlocks p hp π))

set_option maxHeartbeats 1400000 in
/-- The adjacent normalized presentations agree on a pair slice after clearing their denominators. -/
theorem pairSlice_normalized_cleared (a : ℂˣ) (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    (hP : IsNormalizedPresentation S a sw π P) (hQ : IsNormalizedPresentation S a τ π₂ Q)
    (s : Fin n → ℂ) (f : inducedKFinite π s) (k : unitaryCompact ℂ n)
    (u : unitaryCompact ℂ 2) :
    Q.den (S₂ s) * ((P.num s).val f).val (E u.val * k.val) =
      P.den s * ((Q.num (S₂ s)).val (pairSlice p hp (π := π) d hχ hmem s k f)).val u.val := by
  obtain ⟨ds, U, hds, hU, hPU⟩ := hP
  obtain ⟨es, V, hes, hV, hQV⟩ := hQ
  have hds₂ : IsBlockParameters S π₂ (ds ∘ pos₂) := fun i => hds (pos₂ i)
  obtain ⟨hN, hD⟩ := complex_normalizingFactors_eq (π := π₂) (fun i => hπ (pos₂ i))
    τ a es (ds ∘ pos₂) hes hds₂
  rw [hN, hD] at hQV
  let N := normalizingNumerator S sw ds
  let vden := V.den ∘ S₂
  have hNd : Differentiable ℂ N := normalizingNumerator_differentiable sw ds
  have hvd := V.den_differentiable.comp (pairParameter_differentiable p hp)
  obtain ⟨t₀, ht₀⟩ := V.den_ne_zero
  obtain ⟨s₀, hs₀⟩ := pairParameter_surjective p hp t₀
  have hnv : ∃ t, vden t ≠ 0 := ⟨s₀, show V.den (S₂ s₀) ≠ 0 by rwa [hs₀]⟩
  have hNo : IsOpen {t | N t ≠ 0} := isOpen_ne_fun hNd.continuous continuous_const
  have hUo : IsOpen {t | U.den t ≠ 0} := isOpen_ne_fun U.den_differentiable.continuous continuous_const
  have hVo : IsOpen {t | vden t ≠ 0} := isOpen_ne_fun hvd.continuous continuous_const
  have hNn := dense_ne_zero_of_differentiable hNd (exists_normalizingNumerator_ne_zero_of_entire S sw ds)
  have hUn := dense_ne_zero_of_differentiable U.den_differentiable U.den_ne_zero
  have hVn := dense_ne_zero_of_differentiable hvd hnv
  have hnonempty := (hNn.inter_of_isOpen_left (hUn.inter_of_isOpen_left hVn hUo) hNo).nonempty
  refine weighted_pairSlice_num_eq_of_nonempty_open p hp d hχ hmem P Q
    (Q.den_differentiable.comp (pairParameter_differentiable p hp)) P.den_differentiable
    (hNo.inter (hUo.inter hVo)) hnonempty ?_ s f k u
  rintro t ⟨hn, hu, hv⟩ f' k' u'
  let f₂ := pairSlice p hp (π := π) d hχ hmem t k' f'
  have hx := congrArg (fun A : InducedMap π t (permutedBlocks sw π) (permutedParameter sw t) =>
    (A.val f').val (E u'.val * k'.val)) (hPU t)
  have hy := congrArg (fun A : InducedMap π₂ (S₂ t) (permutedBlocks τ π₂)
    (permutedParameter τ (S₂ t)) => (A.val f₂).val u'.val) (hQV (S₂ t))
  have hF := pair_normalizingFactors p hp a ds t
  change (normalizingNumerator S τ (ds ∘ pos₂) (S₂ t) * V.den (S₂ t)) *
      ((Q.num (S₂ t)).val f₂).val u'.val =
    (Q.den (S₂ t) * normalizingDenominator S τ (ds ∘ pos₂) a (S₂ t)) *
      ((V.num (S₂ t)).val f₂).val u'.val at hy
  rw [← hF.1, ← hF.2] at hy
  exact clear_normalizingFactors hn hu hv hx hy
    (pairSlice_unnormalized_cleared p hp d hχ hmem U V hU hV t f' k' u')

/-- At every regular pair of parameters, normalized values agree on the compact pair slice. -/
theorem pairSlice_normalized_value (a : ℂˣ) (hπ : ∀ i, (π i).IsIrreducibleAdmissible)
    (hP : IsNormalizedPresentation S a sw π P) (hQ : IsNormalizedPresentation S a τ π₂ Q)
    (s : Fin n → ℂ) (hPs : P.IsRegularAt s) (hQs : Q.IsRegularAt (S₂ s))
    (f : inducedKFinite π s) (k : unitaryCompact ℂ n) (u : unitaryCompact ℂ 2) :
    ((P.value s).val f).val (E u.val * k.val) =
      ((Q.value (S₂ s)).val (pairSlice p hp (π := π) d hχ hmem s k f)).val u.val := by
  change (P.den s)⁻¹ * ((P.num s).val f).val (E u.val * k.val) =
    (Q.den (S₂ s))⁻¹ * ((Q.num (S₂ s)).val (pairSlice p hp (π := π) d hχ hmem s k f)).val u.val
  rw [← div_eq_inv_mul, ← div_eq_inv_mul, div_eq_div_iff hPs hQs]
  rw [mul_comm _ (Q.den (S₂ s)), mul_comm _ (P.den s)]
  exact pairSlice_normalized_cleared p hp d hχ hmem P Q a hπ hP hQ s f k u

/-- On the common regular locus the normalized ambient and rank-two swaps
have the same compact evaluations on an adjacent pair slice. -/
def ComplexAdjacentNormalizedLocalityStatement : Prop :=
  ∀ {n : ℕ} (p : ℕ) (hp : p + 2 ≤ n) (π : Blocks ℂ (singletons n))
    (d : Fin n → ComplexCharacterData)
    (hχ : ∀ i (v : (π i).KFinite) g, v.val g = (complexSingletonChar d i g : ℂ) * v.val 1)
    (hmem : ∀ i, (fun g => (complexSingletonChar d i g : ℂ)) ∈ (π i).space)
    (a : ℂˣ) (P : SingletonSwapPresentation (ComplexBlock.pos p hp 0) (ComplexBlock.pos p hp 1) π)
    (Q : SingletonSwapPresentation (0 : Fin 2) 1 (pairBlocks p hp π)),
    (∀ i, (π i).IsIrreducibleAdmissible) →
    IsNormalizedPresentation S a (Equiv.swap (ComplexBlock.pos p hp 0) (ComplexBlock.pos p hp 1)) π P →
    IsNormalizedPresentation S a τ (pairBlocks p hp π) Q →
    ∀ (s : Fin n → ℂ), P.IsRegularAt s → Q.IsRegularAt (pairParameter p hp s) →
    ∀ (f : inducedKFinite π s) (k : unitaryCompact ℂ n) (u : unitaryCompact ℂ 2),
    ((P.value s).val f).val (ComplexBlock.block p hp u.val * k.val) =
      ((Q.value (pairParameter p hp s)).val (pairSlice p hp (π := π) d hχ hmem s k f)).val u.val

theorem complexAdjacentNormalizedLocality : ComplexAdjacentNormalizedLocalityStatement := by
  intro n p hp π d hχ hmem a P Q hπ hP hQ s hPs hQs f k u
  exact pairSlice_normalized_value p hp d hχ hmem P Q a hπ hP hQ s hPs hQs f k u

end Langlands.NormalizedIntertwining.Archimedean.ComplexAdjacent
