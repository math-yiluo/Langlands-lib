import Langlands.Representation.NormalizedIntertwining.CocycleShahidiJacquet
import Langlands.Representation.Shahidi.LeviLocalCoefficient
import Langlands.Representation.Shahidi.PinnedEvaluationSphericalJacquet
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The entire spherical Jacquet value -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open Filter GeneralLinear HarmonicAnalysis MeasureTheory NormalizedIntertwining RankinSelberg
open scoped _root_.Topology Pointwise

/-- Cofinal compact-open truncations recover the ordinary value of an
absolutely convergent integral. -/
theorem actionStableIntegral_eq_integral {G X : Type*}
    [Group G] [TopologicalSpace G] [AddCommGroup X] [TopologicalSpace X]
    [IsTopologicalAddGroup X] [SigmaCompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [DistribMulAction G X] {μ : Measure X} {f : X → ℂ} {z : ℂ}
    (hcover : ∀ (Γ : OpenSubgroup G), IsCompact (Γ : Set G) →
      ∀ C : Set X, IsCompact C →
        ∃ L : OpenAddSubgroup X, IsCompact (L : Set X) ∧ C ⊆ (L : Set X) ∧
          ∀ γ ∈ Γ, γ • (L : Set X) ⊆ (L : Set X))
    (hz : HasActionStableIntegral G μ f z) (hi : Integrable f μ) :
    z = ∫ x, f x ∂μ := by
  obtain ⟨Γ, hΓ, K, hK, hz⟩ := hz
  choose L hL hCL hΓL using fun N : ℕ =>
    hcover Γ hΓ (compactCovering X N ∪ (K : Set X)) ((isCompact_compactCovering X N).union hK)
  let F (N : ℕ) := (L N : Set X).indicator f
  have hmeas (N : ℕ) : MeasurableSet (L N : Set X) := (L N).isOpen.measurableSet
  have hlim (x : X) : Tendsto (fun N => F N x) atTop (𝓝 (f x)) := by
    obtain ⟨N, hN⟩ := exists_mem_compactCovering x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (Set.indicator_of_mem (hCL n (Or.inl (compactCovering_subset X hn hN))) f).symm
  have h := tendsto_integral_of_dominated_convergence (μ := μ) (F := F)
    (fun x => ‖f x‖) (fun n => hi.aestronglyMeasurable.indicator (hmeas n)) hi.norm
    (fun n => ae_of_all _ fun x => by
      by_cases hx : x ∈ (L n : Set X)
      · simp only [F, Set.indicator_of_mem hx, le_refl]
      · simp only [F, Set.indicator_of_notMem hx, norm_zero, norm_nonneg])
    (ae_of_all _ hlim)
  have hvalue (n : ℕ) : (∫ x, F n x ∂μ) = z := by
    change (∫ x, (L n : Set X).indicator f x ∂μ) = z
    rw [integral_indicator (hmeas n)]
    exact (hz (L n) (hL n) (fun _ hx => hCL n (Or.inr hx)) (hΓL n)).2
  exact tendsto_nhds_unique tendsto_const_nhds (h.congr hvalue)

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T₀" => F.canonicalTopologicalData
private local instance : TopologicalSpace F.Carrier := (T₀).topology
private local instance : ValuativeRel F.Carrier := (T₀).valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := (T₀).localField
private local instance : MeasurableSpace F.Carrier := borel F.Carrier
private local instance : BorelSpace F.Carrier := ⟨rfl⟩

local notation "ϖ₀" => Unramified.uniformizerUnit_isUniformizingElement F
local notation "q₀" => PadicField.TopologicalData.residueCardinality T₀

private theorem analyticAt_sphericalJacquetScalar (d : ℕ) (s : ℂ) :
    AnalyticAt ℂ (fun z => (1 - spectralPoint q₀ (1 + z)) ^ d) s := by
  have hq : (q₀ : ℂ) ≠ 0 := by
    exact_mod_cast (zero_lt_one.trans (T₀).residueCardinality_gt_one).ne'
  simp only [spectralPoint, Complex.cpow_def_of_ne_zero hq]
  exact (analyticAt_const.sub
    (analyticAt_const.mul (analyticAt_const.add analyticAt_id).neg).cexp').pow d

variable {m n : ℕ} {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)

local notation "hm" => Nat.succ_pos m
local notation "hn" => Nat.succ_pos n
local notation "source" => PadicField.TopologicalData.ShahidiSourceSpace T₀ hm hn
local notation "eval" => PadicField.TopologicalData.shahidiSourceEval T₀ hm hn
local notation "K₀" => maximalCompact T₀ (m + 1 + (n + 1))
local notation "μ" => OpenCell.matrixHaar F (n + 1) (m + 1)

/-- The absolutely convergent spherical Jacquet value extends to every
parameter along a flat normalized spherical family. -/
theorem sphericalJacquet_eq_of_analytic_of_integrable
    (ψ : UnitaryAdditiveCharacter F.Carrier) (hψ : (T₀).additiveConductor ψ = 0)
    (J : ∀ s : ℂ, source s π₁ π₂ →ₗ[ℂ] ℂ)
    (f : ∀ s : ℂ, source s π₁ π₂) (v₁ : V₁) (v₂ : V₂)
    (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ)
    (hf : ∀ s, eval s π₁ π₂ (f s) 1 = pairTensor v₁ v₂)
    (hfix : ∀ s g k, k ∈ K₀ → eval s π₁ π₂ (f s) (g * k) = eval s π₁ π₂ (f s) g)
    (h₁ : ∀ g, ℓ₁ (π₁ g v₁) =
      Spherical.sphericalWhittaker ϖ₀ (Whittaker.standardCharacter ψ m) q₀ (fun _ => 1) g)
    (h₂ : ∀ g, ℓ₂ (π₂ g v₂) =
      Spherical.sphericalWhittaker ϖ₀ (Whittaker.standardCharacter ψ n) q₀ (fun _ => 1) g)
    (ha : ∀ z, AnalyticAt ℂ (fun s => J s (f s)) z)
    (hJ : ∀ s, let j := jacquetIntegrand m n ψ (pairFunctional ℓ₁ ℓ₂) (eval s π₁ π₂ (f s))
      Integrable j μ → J s (f s) = ∫ X, j X ∂μ) :
    ∀ s, J s (f s) = (1 - spectralPoint q₀ (1 + s)) ^ ((m + 1) * (n + 1)) := by
  obtain ⟨σ, hσ⟩ := integral_sphericalShahidiSourceJacquet F π₁ π₂ ψ hψ
  have hs₀ : ((σ + 1 : ℝ) : ℂ) ∈ {s : ℂ | σ < s.re} := by
    change σ < (((σ + 1 : ℝ) : ℂ)).re
    rw [Complex.ofReal_re]
    linarith
  have hO : IsOpen {s : ℂ | σ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have he : (fun s => J s (f s)) =ᶠ[𝓝 ((σ + 1 : ℝ) : ℂ)]
      (fun s => (1 - spectralPoint q₀ (1 + s)) ^ ((m + 1) * (n + 1))) := by
    filter_upwards [hO.mem_nhds hs₀] with s hs
    obtain ⟨hi, hI⟩ := hσ hs (f s) v₁ v₂ ℓ₁ ℓ₂ (hf s) (hfix s) h₁ h₂
    exact (hJ s hi).trans hI
  have hleft : AnalyticOnNhd ℂ (fun s => J s (f s)) Set.univ := fun z _ => ha z
  have hright : AnalyticOnNhd ℂ
      (fun s => (1 - spectralPoint q₀ (1 + s)) ^ ((m + 1) * (n + 1))) Set.univ :=
    fun z _ => analyticAt_sphericalJacquetScalar F _ z
  exact fun s => hleft.eqOn_of_preconnected_of_eventuallyEq hright isPreconnected_univ
    (Set.mem_univ _) he (Set.mem_univ s)

end Langlands.Shahidi
