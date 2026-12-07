import Langlands.Analysis.SeveralComplex.HolomorphicHyperplaneDivision
import Langlands.Global.Factors.HeckeCompletedLFunctionReciprocal
import Langlands.Global.Factors.HeckeEulerProduct
import Mathlib.Analysis.Meromorphic.Order

/-!
# Analytic lemmas for the normalized constant term of the Kazhdan–Patterson Eisenstein series

Lemmas used to show that the constant term of the Kazhdan–Patterson Eisenstein series, normalized
by completed Hecke L-functions, extends holomorphically across the root hyperplanes:

* behaviour of meromorphic functions of one variable along affine lines through a point,
  in the punctured neighbourhood filter;
* a completed Hecke L-function is not identically zero near any point;
* vanishing at a point from vanishing at generic points of a line;
* division of a holomorphic function vanishing on finitely many distinct root hyperplanes
  `n((νᵢ - νⱼ) - (ν₀ᵢ - ν₀ⱼ)) = 0` by the product of their equations.
-/

noncomputable section

open Filter Topology Set

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.NormalizedConstantTerm

/-- An affine map `t ↦ a + b t` with `b ≠ 0` sends the punctured neighbourhoods of `0` to the
punctured neighbourhoods of `a`. -/
theorem tendsto_add_mul_nhdsNE (a b : ℂ) (hb : b ≠ 0) :
    Tendsto (fun t : ℂ => a + b * t) (𝓝[≠] 0) (𝓝[≠] a) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have hc : Continuous (fun t : ℂ => a + b * t) := by fun_prop
    have h := hc.tendsto 0
    simpa using h.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht ⊢
    intro h
    have hbt : b * t = 0 := by linear_combination h
    rcases mul_eq_zero.mp hbt with h1 | h1
    · exact hb h1
    · exact ht h1

/-- A function meromorphic at `a` is analytic at `a + b t` for all small `t ≠ 0`, if `b ≠ 0`. -/
theorem eventually_analyticAt_add_mul {g : ℂ → ℂ} {a : ℂ} (hg : MeromorphicAt g a) {b : ℂ}
    (hb : b ≠ 0) : ∀ᶠ t in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ g (a + b * t) :=
  (tendsto_add_mul_nhdsNE a b hb).eventually hg.eventually_analyticAt

/-- A function meromorphic at `a` and not identically zero near `a` does not vanish at
`a + b t` for all small `t ≠ 0`, if `b ≠ 0`. -/
theorem eventually_ne_zero_add_mul {g : ℂ → ℂ} {a : ℂ} (hg : MeromorphicAt g a)
    (hg0 : ¬ ∀ᶠ s in 𝓝[≠] a, g s = 0) {b : ℂ} (hb : b ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), g (a + b * t) ≠ 0 := by
  rcases hg.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exact absurd h hg0
  · exact (tendsto_add_mul_nhdsNE a b hb).eventually h

/-- A function continuous at `ν` that vanishes at `ν + t v` for all small `t ≠ 0` vanishes at
`ν`. -/
theorem eq_zero_of_eventually_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {F : E → ℂ} {ν v : E} (hF : ContinuousAt F ν)
    (h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), F (ν + t • v) = 0) : F ν = 0 := by
  have hc : Tendsto (fun t : ℂ => F (ν + t • v)) (𝓝[≠] (0 : ℂ)) (𝓝 (F ν)) := by
    have hl : Tendsto (fun t : ℂ => ν + t • v) (𝓝 (0 : ℂ)) (𝓝 ν) := by
      have hcont : Continuous (fun t : ℂ => ν + t • v) := by fun_prop
      simpa using hcont.tendsto 0
    exact (hF.tendsto.comp hl).mono_left nhdsWithin_le_nhds
  have h0 : Tendsto (fun t : ℂ => F (ν + t • v)) (𝓝[≠] (0 : ℂ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (h.mono fun t ht => ht.symm)
  exact tendsto_nhds_unique hc h0

/-- The linear form `ν ↦ n(νᵢ - νⱼ)` of the root `(i, j)`. -/
def rootForm {r : ℕ} (n : ℕ) (q : Fin r × Fin r) : (Fin r → ℂ) →L[ℂ] ℂ :=
  (n : ℂ) • (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) q.1 -
    ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin r => ℂ) q.2)

theorem rootForm_apply {r : ℕ} (n : ℕ) (q : Fin r × Fin r) (ν : Fin r → ℂ) :
    rootForm n q ν = (n : ℂ) * (ν q.1 - ν q.2) := by
  simp [rootForm]

/-- A holomorphic function on an open set vanishing on finitely many distinct root hyperplanes
`νᵢ - νⱼ = ν₀ᵢ - ν₀ⱼ`, `i < j`, is the product of the forms
`n((νᵢ - νⱼ) - (ν₀ᵢ - ν₀ⱼ))` times a holomorphic function. -/
theorem exists_differentiableOn_prod_mul_eq_of_vanishes_on_roots {r : ℕ} (n : ℕ) (hn : n ≠ 0)
    (S : Finset (Fin r × Fin r)) (hS : ∀ q ∈ S, q.1 < q.2) (ν₀ : Fin r → ℂ)
    {W : Set (Fin r → ℂ)} (hW : IsOpen W) {F : (Fin r → ℂ) → ℂ} (hF : DifferentiableOn ℂ F W)
    (hzero : ∀ q ∈ S, ∀ ν ∈ W, ν q.1 - ν q.2 = ν₀ q.1 - ν₀ q.2 → F ν = 0) :
    ∃ h : (Fin r → ℂ) → ℂ, DifferentiableOn ℂ h W ∧
      ∀ ν ∈ W, (∏ q ∈ S, (n : ℂ) * ((ν q.1 - ν q.2) - (ν₀ q.1 - ν₀ q.2))) * h ν = F ν := by
  classical
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hne0 : ∀ q ∈ S, rootForm n q ≠ 0 := by
    intro q hq h0
    have h1 := congrArg (fun L : (Fin r → ℂ) →L[ℂ] ℂ => L (Pi.single q.1 1)) h0
    have hne : q.2 ≠ q.1 := (hS q hq).ne'
    simp [rootForm_apply, hne, hn'] at h1
  have htan : ∀ q ∈ S, ∀ q' ∈ S, q ≠ q' →
      ∃ v, rootForm n q v = 1 ∧ rootForm n q' v = 0 := by
    intro q hq q' hq' hqq'
    have hlt := hS q hq
    have hlt' := hS q' hq'
    by_cases h1 : q.1 = q'.1 ∨ q.1 = q'.2
    · have h2 : q.2 ≠ q'.1 ∧ q.2 ≠ q'.2 := by
        constructor
        · intro h
          rcases h1 with h1 | h1
          · exact absurd (h1.trans h.symm) hlt.ne
          · have : q'.2 < q'.1 := by rw [← h1, ← h]; exact hlt
            exact absurd this (lt_asymm hlt')
        · intro h
          rcases h1 with h1 | h1
          · exact hqq' (Prod.ext h1 h)
          · exact absurd (h1.trans h.symm) hlt.ne
      refine ⟨Pi.single q.2 (-(n : ℂ)⁻¹), ?_, ?_⟩
      · simp [rootForm_apply, hlt.ne, hn']
      · simp [rootForm_apply, h2.1.symm, h2.2.symm]
    · push Not at h1
      refine ⟨Pi.single q.1 ((n : ℂ)⁻¹), ?_, ?_⟩
      · simp [rootForm_apply, hlt.ne', hn']
      · simp [rootForm_apply, h1.1.symm, h1.2.symm]
  have hz : ∀ q ∈ S, ∀ ν ∈ W, rootForm n q ν = rootForm n q ν₀ → F ν = 0 := by
    intro q hq ν hν hc
    rw [rootForm_apply, rootForm_apply] at hc
    exact hzero q hq ν hν (mul_left_cancel₀ hn' hc)
  obtain ⟨h, hh, heq⟩ :=
    Langlands.Analysis.SeveralComplex.exists_differentiableOn_smul_eq_of_vanishes_on_hyperplanes
      S (rootForm n) (fun q => rootForm n q ν₀) hW hF hne0 htan hz
  refine ⟨h, hh, fun ν hν => ?_⟩
  rw [← heq ν hν, smul_eq_mul]
  congr 1
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [rootForm_apply, rootForm_apply, ← mul_sub]

end Langlands.KazhdanPatterson.NormalizedConstantTerm

namespace Langlands.Global

open Filter Topology

variable {K : Type*} [Field K] [NumberField K]

/-- A completed Hecke L-function is not identically zero near any point. -/
theorem HeckeCharacter.IsCompletedLFunction.not_eventually_eq_zero {χ : HeckeCharacter K}
    {Λ : ℂ → ℂ} (hΛ : χ.IsCompletedLFunction Λ) (a : ℂ) : ¬ ∀ᶠ s in 𝓝[≠] a, Λ s = 0 := by
  have hmero : MeromorphicOn Λ Set.univ := hΛ.1
  obtain ⟨β, hβ⟩ := HeckeEulerProduct.exists_norm_finiteComponent_uniformizer χ
  obtain ⟨D, -, hD⟩ := hΛ.exists_mul_mul_eq_one hβ
  set s₁ : ℂ := ((2 - β : ℝ) : ℂ)
  have hs₁ : 1 < β + s₁.re := by simp [s₁]
  -- near `s₁`, `Λ` is analytic and nonzero at every point other than `s₁`
  have hne : ∀ᶠ s in 𝓝[≠] s₁, Λ s ≠ 0 := by
    have hre : ∀ᶠ s in 𝓝[≠] s₁, 1 < β + s.re := by
      have hopen : IsOpen {s : ℂ | 1 < β + s.re} :=
        isOpen_lt continuous_const (continuous_const.add Complex.continuous_re)
      exact nhdsWithin_le_nhds (hopen.mem_nhds hs₁)
    filter_upwards [hre, (hmero s₁ (Set.mem_univ _)).eventually_analyticAt] with s hs han h0
    have h1 := hD s hs han
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  intro h
  have hord₁ : meromorphicOrderAt Λ s₁ ≠ ⊤ := by
    rw [Ne, meromorphicOrderAt_eq_top_iff]
    intro hz
    exact (hz.and hne).exists.elim fun s hs => hs.2 hs.1
  have hord : meromorphicOrderAt Λ a = ⊤ := meromorphicOrderAt_eq_top_iff.mpr h
  exact (hmero.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ s₁) (Set.mem_univ a) hord₁) hord

end Langlands.Global

namespace Langlands.KazhdanPatterson.NormalizedConstantTerm

open Filter Topology Set

/-- The value at `ν + t v` of the root expression `n(νᵢ - νⱼ)` is affine in `t`. -/
theorem root_add_smul {r : ℕ} (n : ℕ) (p : Fin r × Fin r) (ν v : Fin r → ℂ) (t : ℂ) :
    (n : ℂ) * ((ν + t • v) p.1 - (ν + t • v) p.2) =
      (n : ℂ) * (ν p.1 - ν p.2) + ((n : ℂ) * (v p.1 - v p.2)) * t := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The direction `k ↦ k` along which every root expression `n(νᵢ - νⱼ)`, `i ≠ j`, is
nonconstant. -/
def genericDirection (r : ℕ) : Fin r → ℂ := fun k => ((k : ℕ) : ℂ)

theorem genericDirection_sub_ne_zero {r : ℕ} (n : ℕ) (hn : n ≠ 0) {p : Fin r × Fin r}
    (hp : p.1 ≠ p.2) : (n : ℂ) * (genericDirection r p.1 - genericDirection r p.2) ≠ 0 := by
  refine mul_ne_zero (Nat.cast_ne_zero.mpr hn) ?_
  intro h
  apply hp
  have h' : ((p.1 : ℕ) : ℂ) = ((p.2 : ℕ) : ℂ) := sub_eq_zero.mp h
  exact Fin.ext (by exact_mod_cast h')

/-- Along a line with nonconstant root expression, a meromorphic function that is not locally
zero is analytic and nonzero at the shifted root value for all small `t ≠ 0`. -/
theorem eventually_root_line {r : ℕ} (n : ℕ) (p : Fin r × Fin r) (ν v : Fin r → ℂ)
    (hv : (n : ℂ) * (v p.1 - v p.2) ≠ 0) (c : ℂ) {g : ℂ → ℂ} (hg : MeromorphicOn g Set.univ)
    (hg0 : ∀ a, ¬ ∀ᶠ s in 𝓝[≠] a, g s = 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ g (c + (n : ℂ) * ((ν + t • v) p.1 - (ν + t • v) p.2)) ∧
      g (c + (n : ℂ) * ((ν + t • v) p.1 - (ν + t • v) p.2)) ≠ 0 := by
  set a : ℂ := c + (n : ℂ) * (ν p.1 - ν p.2)
  have h1 := eventually_analyticAt_add_mul (hg a (Set.mem_univ a)) hv
  have h2 := eventually_ne_zero_add_mul (hg a (Set.mem_univ a)) (hg0 a) hv
  filter_upwards [h1, h2] with t ht1 ht2
  have he : c + (n : ℂ) * ((ν + t • v) p.1 - (ν + t • v) p.2) =
      a + ((n : ℂ) * (v p.1 - v p.2)) * t := by
    rw [root_add_smul]; simp only [a]; ring
  rw [he]
  exact ⟨ht1, ht2⟩

/-- Along a line with nonconstant root expression, the root form
`n((νᵢ - νⱼ) - (ν₀ᵢ - ν₀ⱼ))` is nonzero for all small `t ≠ 0`. -/
theorem eventually_rootForm_ne_zero {r : ℕ} (n : ℕ) (p : Fin r × Fin r) (ν₀ ν v : Fin r → ℂ)
    (hv : (n : ℂ) * (v p.1 - v p.2) ≠ 0) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ),
      (n : ℂ) * (((ν + t • v) p.1 - (ν + t • v) p.2) - (ν₀ p.1 - ν₀ p.2)) ≠ 0 := by
  have hid : MeromorphicOn (fun s : ℂ => s) Set.univ := fun s _ => analyticAt_id.meromorphicAt
  have hid0 : ∀ a : ℂ, ¬ ∀ᶠ s in 𝓝[≠] a, (fun s : ℂ => s) s = 0 := by
    intro a h
    have h' : ∀ᶠ s in 𝓝[≠] a, s = (0 : ℂ) := h
    rcases eq_or_ne a 0 with rfl | ha
    · exact (h'.and self_mem_nhdsWithin).exists.elim fun s hs => hs.2 hs.1
    · have hne : ∀ᶠ s in 𝓝[≠] a, s ≠ (0 : ℂ) :=
        nhdsWithin_le_nhds (isOpen_ne.mem_nhds ha)
      exact (h'.and hne).exists.elim fun s hs => hs.2 hs.1
  have h := eventually_root_line n p ν v hv (-(n : ℂ) * (ν₀ p.1 - ν₀ p.2)) hid hid0
  filter_upwards [h] with t ht
  have he : (n : ℂ) * (((ν + t • v) p.1 - (ν + t • v) p.2) - (ν₀ p.1 - ν₀ p.2)) =
      -(n : ℂ) * (ν₀ p.1 - ν₀ p.2) + (n : ℂ) * ((ν + t • v) p.1 - (ν + t • v) p.2) := by ring
  rw [he]
  exact ht.2

end Langlands.KazhdanPatterson.NormalizedConstantTerm
