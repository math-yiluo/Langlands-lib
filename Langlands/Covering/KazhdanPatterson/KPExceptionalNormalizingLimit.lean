import Langlands.Covering.KazhdanPatterson.KPExceptionalRootCharacterPowers
import Langlands.Global.Factors.HeckeCompletedLFunctionNormPower

/-!
# The limit of the normalizing product at an exceptional point

At an exceptional quasicharacter of the cover built from the Hilbert symbol of Kazhdan and
Patterson, the product `∏_{i<j} Λ i j (1 + n(ν_i - ν_j))` of the completed L-functions of the
root characters tends to a positive real number as `ν → 0` through the points where every factor
is analytic (`kpWeil_tendsto_normalizingProduct`). This is the constant `a` of Theorem II.2.3 of
Kazhdan and Patterson (§II.2, p. 121).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter Langlands.Global NumberField KTheory
open scoped NNReal _root_.Topology

attribute [local instance] trivialCoefficientAction

universe u

section WeilHilbert

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K,
    J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)
  (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
    (a b : (placeCompletion K v)ˣ),
    ρ v (typeASteinbergDefect α a b) =
      (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)

local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

include hcoeff in
/-- At an exceptional quasicharacter `ω` of the cover built from the Hilbert symbol of Kazhdan and
Patterson, with root characters `χ i j` and completed L-functions `Λ i j`, the product
`∏_{i<j} Λ i j (1 + n(ν_i - ν_j))` tends to a positive real number `a` as `ν → 0` through the
points where every factor is analytic. -/
theorem kpWeil_tendsto_normalizingProduct (ω : kpPowerCenterPreimage D₀ c →* ℂˣ)
    (hω : IsKPAdelicExceptionalCharacter D₀ c ω) (χ : Fin r → Fin r → HeckeCharacter K)
    (hχ : ∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D₀ c ω i j (χ i j))
    (Λ : Fin r → Fin r → ℂ → ℂ) (hΛ : ∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) :
    ∃ a : ℝ, 0 < a ∧
      Tendsto
        (fun ν : Fin r → ℂ =>
          ∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
            Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2)))
        (𝓝[{ν | ∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (1 + n * (ν i - ν j))}] 0)
        (𝓝 (a : ℂ)) := by
  classical
  have hloc : ∀ p : Fin r × Fin r, ∃ (G : ℂ → ℂ) (b : ℝ), AnalyticAt ℂ G 1 ∧ 0 < b ∧ G 1 = b ∧
      (p.1 < p.2 → ∀ᶠ z in 𝓝 (1 : ℂ), AnalyticAt ℂ (Λ p.1 p.2) z → Λ p.1 p.2 z = G z) := by
    intro p
    by_cases hp : p.1 < p.2
    · have hk : 1 ≤ p.2.val - p.1.val := by
        have : p.1.val < p.2.val := hp
        omega
      obtain ⟨G, b, hG, hb, hGb, hev⟩ := (hΛ p.1 p.2 hp).exists_pos_eq_of_eq_full_pow hk
        (kpWeil_onIdeles_eq_full_pow hζ c hc ρ hJ s hs hcoeff ω hω hp (hχ _ _ hp))
      exact ⟨G, b, hG, hb, hGb, fun _ => hev⟩
    · exact ⟨fun _ => 1, 1, analyticAt_const, one_pos, by simp, fun h => absurd h hp⟩
  choose G b hG hb hGb hev using hloc
  set S := Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2) with hS
  refine ⟨∏ p ∈ S, b p, Finset.prod_pos fun p _ => hb p, ?_⟩
  have harg : ∀ p : Fin r × Fin r,
      Tendsto (fun ν : Fin r → ℂ => 1 + (n : ℂ) * (ν p.1 - ν p.2)) (𝓝 0) (𝓝 1) := by
    intro p
    have hcont : Continuous (fun ν : Fin r → ℂ => 1 + (n : ℂ) * (ν p.1 - ν p.2)) := by fun_prop
    simpa using hcont.tendsto 0
  have hlim : Tendsto (fun ν : Fin r → ℂ => ∏ p ∈ S, G p (1 + n * (ν p.1 - ν p.2)))
      (𝓝 0) (𝓝 ((∏ p ∈ S, b p : ℝ) : ℂ)) := by
    rw [Complex.ofReal_prod]
    refine tendsto_finsetProd _ fun p _ => ?_
    rw [← hGb p]
    exact (hG p).continuousAt.tendsto.comp (harg p)
  refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
  have hev' : ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ), ∀ p ∈ S,
      AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (ν p.1 - ν p.2)) →
        Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2)) = G p (1 + n * (ν p.1 - ν p.2)) := by
    rw [Filter.eventually_all_finset]
    intro p hp
    exact (harg p).eventually (hev p (Finset.mem_filter.mp hp).2)
  filter_upwards [nhdsWithin_le_nhds hev', self_mem_nhdsWithin] with ν hν hνA
  exact Finset.prod_congr rfl fun p hp =>
    (hν p hp (hνA p.1 p.2 (Finset.mem_filter.mp hp).2)).symm

end WeilHilbert

end Langlands.KazhdanPatterson
