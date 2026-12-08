import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexAdjacentSlice
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedStrictTransfer

/-! # Continuation of the complex adjacent pair integral -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean.ComplexAdjacent

open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
  Langlands.Analysis.SeveralComplex Langlands.HarmonicAnalysis BlockShape MeasureTheory

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

private theorem num_apply_compact {m : ℕ} {B B' : BlockShape m}
    {π : Blocks ℂ B} {π' : Blocks ℂ B'} {ι : Type} [Fintype ι]
    {θ : (ι → ℂ) → Fin B.length → ℂ} {θ' : (ι → ℂ) → Fin B'.length → ℂ}
    (P : MeromorphicFamily π π' θ θ') (t : ι → ℂ)
    (f : inducedKFinite π (θ t)) (k : unitaryCompact ℂ m) :
    ((P.num t).val f).val k.val = P.chartNumerator t (compactRestriction f) k 1 := by
  rw [apply_eq_compactRestriction_one, P.chart]

private theorem num_apply_eq_den_mul_value {m : ℕ} {B B' : BlockShape m}
    {π : Blocks ℂ B} {π' : Blocks ℂ B'} {ι : Type} [Fintype ι]
    {θ : (ι → ℂ) → Fin B.length → ℂ} {θ' : (ι → ℂ) → Fin B'.length → ℂ}
    (P : MeromorphicFamily π π' θ θ') {t : ι → ℂ} (ht : P.IsRegularAt t)
    (f : inducedKFinite π (θ t)) (g : Langlands.GeneralLinear m ℂ) :
    ((P.num t).val f).val g = P.den t * ((P.value t).val f).val g := by
  have h : P.den t • P.value t = P.num t := smul_inv_smul₀ ht _
  exact (congrArg (fun A : InducedMap π (θ t) π' (θ' t) => (A.val f).val g) h).symm

/-- The type of a presentation for a transposition of two complex singleton blocks. -/
abbrev SingletonSwapPresentation {m : ℕ} (i j : Fin m) (π : Blocks ℂ (singletons m)) :=
  MeromorphicFamily (B := singletons m) (B' := permutedShape (singletons m) (Equiv.swap i j))
    π (permutedBlocks (B := singletons m) (Equiv.swap i j) π) id
    (permutedParameter (B := singletons m) (Equiv.swap i j))

variable {n : ℕ} (p : ℕ) (hp : p + 2 ≤ n)

local notation "pos₂" => ComplexBlock.pos p hp
local notation "E" => ComplexBlock.block p hp
local notation "sw" => Equiv.swap (pos₂ 0) (pos₂ 1)
local notation "τ" => Equiv.swap (0 : Fin 2) 1
local notation "S₂" => pairParameter p hp

/-- The common modulus shift cancels in the rank-one parameter difference. -/
theorem pairParameter_sub (s : Fin n → ℂ) (i j : Fin 2) :
    S₂ s i - S₂ s j = s (pos₂ i) - s (pos₂ j) := by
  unfold pairParameter
  ring

/-- The map to the pair parameters is complex affine. -/
theorem pairParameter_differentiable : Differentiable ℂ (S₂ : (Fin n → ℂ) → Fin 2 → ℂ) :=
  differentiable_pi.2 fun i => (differentiable_apply (pos₂ i)).add_const _

variable {π : Blocks ℂ (singletons n)} (d : Fin n → ComplexCharacterData)
  (hχ : ∀ i (v : (π i).KFinite) g, v.val g = (complexSingletonChar d i g : ℂ) * v.val 1)
  (hmem : ∀ i, (fun g => (complexSingletonChar d i g : ℂ)) ∈ (π i).space)

local notation "π₂" => pairBlocks p hp π

variable (P : SingletonSwapPresentation (ComplexBlock.pos p hp 0) (ComplexBlock.pos p hp 1) π)
  (Q : SingletonSwapPresentation (0 : Fin 2) 1 (pairBlocks p hp π))

set_option maxHeartbeats 400000 in
/-- A weighted identity between ambient and pair numerator evaluations continues
from any nonempty open set to the whole parameter space. -/
theorem weighted_pairSlice_num_eq_of_nonempty_open {α β : (Fin n → ℂ) → ℂ}
    (hα : Differentiable ℂ α) (hβ : Differentiable ℂ β)
    {V : Set (Fin n → ℂ)} (hopen : IsOpen V) (hne : V.Nonempty)
    (heq : ∀ s ∈ V, ∀ (f : inducedKFinite π s) (k : unitaryCompact ℂ n)
        (u : unitaryCompact ℂ 2),
      α s * ((P.num s).val f).val (E u.val * k.val) =
        β s * ((Q.num (S₂ s)).val (pairSlice p hp (π := π) d hχ hmem s k f)).val u.val) :
    ∀ (s : Fin n → ℂ) (f : inducedKFinite π s) (k : unitaryCompact ℂ n)
      (u : unitaryCompact ℂ 2),
      α s * ((P.num s).val f).val (E u.val * k.val) =
        β s * ((Q.num (S₂ s)).val (pairSlice p hp (π := π) d hχ hmem s k f)).val u.val := by
  obtain ⟨t₀, ht₀⟩ := hne
  intro s f k u
  let q : unitaryCompact ℂ n := ⟨E u.val * k.val,
    mul_mem (ComplexBlock.block_mem_unitaryCompact p hp u.property) k.property⟩
  let f₂ := pairSlice p hp (π := π) d hχ hmem s k f
  let l (t : Fin n → ℂ) := α t * P.chartNumerator t (compactRestriction f) q 1
  let r (t : Fin n → ℂ) := β t * Q.chartNumerator (S₂ t) (compactRestriction f₂) u 1
  have hd : Differentiable ℂ (fun t => l t - r t) :=
    (hα.mul (P.chartNumerator_differentiable (compactRestriction f) q 1)).sub
      (hβ.mul ((Q.chartNumerator_differentiable (compactRestriction f₂) u 1).comp
        (pairParameter_differentiable p hp)))
  have he (t : Fin n → ℂ) (ht : t ∈ V) : l t = r t := by
    let v := changeExponents (singletons n) π s t f
    have hv := heq t ht v k u
    change α t * ((P.num t).val v).val q.val =
      β t * ((Q.num (S₂ t)).val (pairSlice p hp (π := π) d hχ hmem t k v)).val u.val at hv
    rw [num_apply_compact, num_apply_compact] at hv
    have hvc : compactRestriction v = compactRestriction f :=
      compactRestriction_changeExponents (singletons n) π s t f
    have hv₂c : compactRestriction (pairSlice p hp (π := π) d hχ hmem t k v) =
        compactRestriction f₂ := by
      rw [pairSlice_changeExponents p hp (π := π) d hχ hmem s t k f]
      exact compactRestriction_changeExponents (singletons 2) π₂ (S₂ s) (S₂ t) f₂
    rw [hvc, hv₂c] at hv
    exact hv
  have hz : (fun t => l t - r t) = 0 := eq_zero_of_eventuallyEq_zero hd
    (Filter.eventually_of_mem (hopen.mem_nhds ht₀) fun t ht => sub_eq_zero.mpr (he t ht))
  have hs : l s = r s := sub_eq_zero.mp (congrFun hz s)
  change α s * ((P.num s).val f).val q.val = β s * ((Q.num (S₂ s)).val f₂).val u.val
  rwa [num_apply_compact, num_apply_compact]

set_option maxHeartbeats 400000 in
/-- The ambient and pair presentations of the unnormalized swap agree after
clearing denominators at every compact evaluation. -/
theorem pairSlice_unnormalized_cleared {μ : AdditiveHaarMeasure ℂ}
    (hP : IsUnnormalizedPresentation μ sw π P)
    (hQ : IsUnnormalizedPresentation μ τ π₂ Q)
    (s : Fin n → ℂ) (f : inducedKFinite π s) (k : unitaryCompact ℂ n)
    (u : unitaryCompact ℂ 2) :
    Q.den (S₂ s) * ((P.num s).val f).val (E u.val * k.val) =
      P.den s * ((Q.num (S₂ s)).val (pairSlice p hp (π := π) d hχ hmem s k f)).val u.val := by
  obtain ⟨cP, hP⟩ := hP
  obtain ⟨cQ, hQ⟩ := hQ
  obtain ⟨hopen, hne⟩ := inversionChamber_open_nonempty (B := singletons n) (σ := sw) (max cP cQ)
  refine weighted_pairSlice_num_eq_of_nonempty_open p hp d hχ hmem P Q
    (Q.den_differentiable.comp (pairParameter_differentiable p hp)) P.den_differentiable
    hopen hne ?_ s f k u
  intro t ht v k' u'
  have hPgap : ∀ ij ∈ permutationInversions n sw, cP < (t ij.1 - t ij.2).re :=
    fun ij hij => (le_max_left cP cQ).trans_lt (ht ij hij)
  have hQgap : ∀ ij ∈ permutationInversions 2 τ, cQ < (S₂ t ij.1 - S₂ t ij.2).re := by
    intro ij hij
    rw [permutationInversions_adjacentSwap (i := (0 : Fin 2)) (j := 1) rfl,
      Finset.mem_singleton] at hij
    subst ij
    rw [pairParameter_sub]
    apply (le_max_right cP cQ).trans_lt
    exact ht (pos₂ 0, pos₂ 1) (by rw [permutationInversions_adjacentSwap (ComplexBlock.hj_pos p hp).symm,
      Finset.mem_singleton])
  obtain ⟨hPt, hPint⟩ := hP t hPgap
  obtain ⟨hQt, hQint⟩ := hQ (S₂ t) hQgap
  let v₂ := pairSlice p hp (π := π) d hχ hmem t k' v
  have hv : ((P.value t).val v).val (E u'.val * k'.val) = ((Q.value (S₂ t)).val v₂).val u'.val :=
    (hPint v (E u'.val * k'.val)).2.symm.trans
      ((pairSlice_adjacentSwap_integral p hp (π := π) d hχ hmem μ.measure t k' v u'.val).trans
        (hQint v₂ u'.val).2)
  rw [num_apply_eq_den_mul_value P hPt, num_apply_eq_den_mul_value Q hQt, hv]
  exact mul_left_comm _ _ _

/-- The two unnormalized presentations of an adjacent inversion integral on a
pair slice have equal compact evaluations after clearing denominators. -/
def ComplexAdjacentUnnormalizedContinuationStatement : Prop :=
  ∀ {n : ℕ} (p : ℕ) (hp : p + 2 ≤ n) (π : Blocks ℂ (singletons n))
    (d : Fin n → ComplexCharacterData)
    (hχ : ∀ i (v : (π i).KFinite) g, v.val g = (complexSingletonChar d i g : ℂ) * v.val 1)
    (hmem : ∀ i, (fun g => (complexSingletonChar d i g : ℂ)) ∈ (π i).space)
    (P : SingletonSwapPresentation (ComplexBlock.pos p hp 0) (ComplexBlock.pos p hp 1) π)
    (Q : SingletonSwapPresentation (0 : Fin 2) 1 (pairBlocks p hp π))
    (μ : AdditiveHaarMeasure ℂ),
    IsUnnormalizedPresentation μ (Equiv.swap (ComplexBlock.pos p hp 0) (ComplexBlock.pos p hp 1)) π P →
    IsUnnormalizedPresentation μ τ (pairBlocks p hp π) Q →
    ∀ (s : Fin n → ℂ) (f : inducedKFinite π s) (k : unitaryCompact ℂ n) (u : unitaryCompact ℂ 2),
    Q.den (pairParameter p hp s) * ((P.num s).val f).val (ComplexBlock.block p hp u.val * k.val) =
      P.den s * ((Q.num (pairParameter p hp s)).val (pairSlice p hp (π := π) d hχ hmem s k f)).val u.val

theorem complexAdjacentUnnormalizedContinuation : ComplexAdjacentUnnormalizedContinuationStatement := by
  intro n p hp π d hχ hmem P Q μ hP hQ s f k u
  exact pairSlice_unnormalized_cleared p hp d hχ hmem P Q hP hQ s f k u

end Langlands.NormalizedIntertwining.Archimedean.ComplexAdjacent
