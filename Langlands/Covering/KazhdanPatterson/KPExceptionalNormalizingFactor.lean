import Langlands.Covering.KazhdanPatterson.KPExceptionalRootCharacters
import Langlands.Global.Factors.HeckeCompletedLFunctionReciprocal

/-!
# The normalizing factor of the residue at an exceptional point

At an exceptional quasicharacter `ω` with real exponent, let `Λ i j` be completed L-functions of
the root characters `χ i j` of `ω`. The reciprocal `(∏_{i<j} Λ i j (n(ν i - ν j)))⁻¹` of the
normalizing product of `IsKPExceptionalResidue` agrees, near `ν = 0` and wherever every factor is
holomorphic, with a function holomorphic at `0`. For a simple root, `χ i j` is the idele norm,
and its completed L-function does not vanish at `0`. For any other root `(i, j)`, `χ i j` has
absolute value `‖·‖^(j-i)` with `j - i ≥ 2`, so `0` lies in the half-plane of absolute
convergence of its Euler product.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Covering.GenuineAutomorphic NumberField Filter Topology
open scoped NNReal

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A} {c : ℤ}

/-- At an exceptional quasicharacter with real exponent, the reciprocal of the completed
L-function `Λ` of the root character of `(i, j)`, `i < j`, agrees near `0` with a function
holomorphic at `0`, wherever `Λ` is holomorphic. -/
theorem IsKPAdelicExceptionalCharacter.exists_analyticAt_inv_completedLFunction
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPAdelicExceptionalCharacter D c ω) (hl : IsKPEisensteinExponent D c ω l)
    {i j : Fin r} (hij : i < j) {χ : HeckeCharacter K}
    (hχ : IsKPRootPowerHeckeCharacter D c ω i j χ) {Λ : ℂ → ℂ}
    (hΛ : χ.IsCompletedLFunction Λ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g 0 ∧ ∀ᶠ s in 𝓝 0, AnalyticAt ℂ Λ s → g s = (Λ s)⁻¹ := by
  by_cases hs : j.val = i.val + 1
  · exact hΛ.exists_analyticAt_inv_eq_of_eq_norm (hω.rootCharacter_eq hs hχ)
  · have hβ := HeckeEulerProduct.norm_finiteComponent_uniformizer_of_norm_onIdeles
      (hω.norm_rootCharacter hl hij hχ)
    refine hΛ.exists_analyticAt_inv_eq hβ ?_
    have h2 : i.val + 2 ≤ j.val := by
      have := Fin.lt_def.mp hij
      omega
    have h2' : (i.val : ℝ) + 2 ≤ j.val := by exact_mod_cast h2
    simp only [Complex.zero_re, add_zero]
    linarith

/-- At an exceptional quasicharacter with real exponent, with completed L-functions `Λ i j` of
the root characters, there is a function `C` holomorphic at `0` on `ℂ^r` that agrees near `0`
with `(∏_{i<j} Λ i j (n(ν i - ν j)))⁻¹` wherever every `Λ i j` is holomorphic at
`n(ν i - ν j)`. -/
theorem IsKPAdelicExceptionalCharacter.exists_analyticAt_normalizingFactor
    {ω : kpPowerCenterPreimage D c →* ℂˣ} {l : Fin r → ℝ}
    (hω : IsKPAdelicExceptionalCharacter D c ω) (hl : IsKPEisensteinExponent D c ω l)
    {χ : Fin r → Fin r → HeckeCharacter K}
    (hχ : ∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j))
    {Λ : Fin r → Fin r → ℂ → ℂ}
    (hΛ : ∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) :
    ∃ C : (Fin r → ℂ) → ℂ, AnalyticAt ℂ C 0 ∧
      ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ),
        (∀ i j : Fin r, i < j → AnalyticAt ℂ (Λ i j) (n * (ν i - ν j))) →
        C ν = (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
          Λ p.1 p.2 (n * (ν p.1 - ν p.2)))⁻¹ := by
  classical
  have hg : ∀ p : Fin r × Fin r, ∃ g : ℂ → ℂ, p.1 < p.2 →
      AnalyticAt ℂ g 0 ∧ ∀ᶠ s in 𝓝 0, AnalyticAt ℂ (Λ p.1 p.2) s → g s = (Λ p.1 p.2 s)⁻¹ := by
    intro p
    by_cases hp : p.1 < p.2
    · obtain ⟨g, hg⟩ := hω.exists_analyticAt_inv_completedLFunction hl hp (hχ _ _ hp)
        (hΛ _ _ hp)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose g hg using hg
  set P := Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2)
  let L : Fin r × Fin r → (Fin r → ℂ) → ℂ := fun p ν => n * (ν p.1 - ν p.2)
  have hL : ∀ p, AnalyticAt ℂ (L p) 0 := by
    rintro ⟨i, j⟩
    have hi : AnalyticAt ℂ (fun ν : Fin r → ℂ => ν i) 0 :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) i).analyticAt 0
    have hj : AnalyticAt ℂ (fun ν : Fin r → ℂ => ν j) 0 :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) j).analyticAt 0
    exact analyticAt_const.mul (hi.sub hj)
  have hL0 : ∀ p, L p 0 = 0 := fun p => by simp [L]
  refine ⟨fun ν => ∏ p ∈ P, g p (L p ν), ?_, ?_⟩
  · refine Finset.analyticAt_fun_prod P (fun p hp => ?_)
    have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hgp : AnalyticAt ℂ (g p) (L p 0) := by rw [hL0]; exact (hg p hp').1
    exact hgp.comp (hL p)
  · have hev : ∀ p ∈ P, ∀ᶠ ν in 𝓝 (0 : Fin r → ℂ),
        AnalyticAt ℂ (Λ p.1 p.2) (L p ν) → g p (L p ν) = (Λ p.1 p.2 (L p ν))⁻¹ := by
      intro p hp
      have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hcont : Tendsto (L p) (𝓝 0) (𝓝 0) := by
        have := (hL p).continuousAt.tendsto
        rwa [hL0] at this
      exact hcont.eventually (hg p hp').2
    filter_upwards [(eventually_all_finset P).mpr hev] with ν hν hΛν
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp' : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    exact hν p hp (hΛν p.1 p.2 hp')

end Langlands.KazhdanPatterson
