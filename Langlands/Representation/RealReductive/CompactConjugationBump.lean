import Langlands.Representation.RealReductive.CoefficientLocalAverages
import Langlands.Representation.RealReductive.FullSliceRegularCharacter
import Langlands.Representation.RealReductive.Induction

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Langlands.Analysis
open scoped ContDiff Manifold Topology

namespace Langlands.RealReductive.RealReductiveGroup

open private Langlands.RealReductive.exists_conjugation_invariant_compact from
  Langlands.Representation.RealReductive.CoefficientLocalAverages

attribute [local instance] maximalCompactMeasurableSpace maximalCompactBorelSpace

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

local notation "K" => R.maximalCompact
local notation "I" => 𝓘(ℝ, R.lieAlgebra)

private theorem exists_compactConjugationBump (h₀ : R.zeroGroup = ⊤)
    (hs : R.lieSplitComponent = ⊥) {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ b : G → ℝ, (fun g => (b g : ℂ)) ∈ TestFunction R 1 ∧ Continuous b ∧
      HasCompactSupport b ∧ (∀ g, 0 ≤ b g) ∧ b 1 = 1 ∧ Function.support b ⊆ U ∧
      ∀ (k : K) (g : G), b ((k : G) * g * (k : G)⁻¹) = b g := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  let := R.lieGroup ∞
  let : T2Space G := R.isEmbedding.t2Space
  let := R.secondCountableTopology
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  obtain ⟨s, hsU, hsc, hs1, hsinv⟩ :=
    Langlands.RealReductive.exists_conjugation_invariant_compact K R.isCompact_maximalCompact U hU
  obtain ⟨φ, hφ, hφr, hφs, hφ1⟩ := exists_contMDiff_support_eq_eq_one_iff I (n := ⊤)
    isOpen_interior isClosed_singleton (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hs1))
  let F (p : G × G) : ℂ := φ (p.2 * p.1 * p.2⁻¹)
  have hF : ContMDiff ((I).prod (I)) 𝓘(ℝ, ℂ) ∞ F :=
    Complex.ofRealCLM.contDiff.contMDiff.comp (hφ.comp
      ((contMDiff_snd.mul contMDiff_fst).mul contMDiff_snd.inv))
  let b (g : G) : ℝ := ∫ k : K, φ ((k : G) * g * (k : G)⁻¹) ∂R.maximalCompactHaar
  have hb : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun g => (b g : ℂ)) := by
    have h := CompactManifoldVectorIntegral.contMDiff_weightedIntegral R.maximalCompactHaar
      (1 : C(K, ℂ)) (⟨Subtype.val, continuous_subtype_val⟩ : C(K, G)) hF
    simpa only [b, integral_complex_ofReal, ContinuousMap.one_apply, one_smul, ContinuousMap.coe_mk, F] using h
  have hbs : Function.support b ⊆ s := by
    intro g hg
    by_contra hn
    apply hg
    apply integral_eq_zero_of_ae
    filter_upwards with k
    by_contra h
    apply hn
    apply (hsinv k k.2 g).mp
    exact interior_subset (hφs ▸ (show (k : G) * g * (k : G)⁻¹ ∈ Function.support φ from h))
  have hbc : HasCompactSupport b :=
    hsc.of_isClosed_subset isClosed_closure (closure_minimal hbs hsc.isClosed)
  refine ⟨b, (R.mem_testFunction_of_fullSlice h₀ hs).mpr
    ⟨hb, hbc.comp_left Complex.ofReal_zero⟩, ?_, hbc, fun g => integral_nonneg
      (fun k => (hφr (mem_range_self _)).1), ?_, hbs.trans hsU, ?_⟩
  · simpa only [Function.comp_def, Complex.ofReal_re] using Complex.continuous_re.comp hb.continuous
  · simp [b, (hφ1 1).mp (mem_singleton _)]
  · intro a g
    unfold b
    rw [← integral_mul_right_eq_self (μ := R.maximalCompactHaar)
      (fun k : K => φ ((k : G) * g * (k : G)⁻¹)) a]
    simp only [Subgroup.coe_mul, mul_inv_rev, mul_assoc]

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]

/-- Smooth tests of mass one and norm integral one, invariant by compact
conjugation and with support shrinking to the identity. -/
theorem exists_compactConjugationSequence (h₀ : R.zeroGroup = ⊤)
    (hs : R.lieSplitComponent = ⊥) :
    ∃ f : ℕ → TestFunction R 1,
      (∀ n, (∫ g : R.zeroGroup, (f n).val g ∂μ) = 1) ∧
      (∀ n, (∫ g : R.zeroGroup, ‖(f n).val g‖ ∂μ) = 1) ∧
      (∀ n (k : K) (g : G), (f n).val ((k : G) * g * (k : G)⁻¹) = (f n).val g) ∧
      ∀ V ∈ 𝓝 (1 : R.zeroGroup), ∀ᶠ n in atTop,
        Function.support (fun g : R.zeroGroup => (f n).val g) ⊆ V := by
  let := R.secondCountableTopology
  obtain ⟨U, hU⟩ := (𝓝 (1 : G)).exists_antitone_basis
  choose b hb hc hcs hp h1 hu hi using fun n => R.exists_compactConjugationBump h₀ hs (hU.mem n)
  let m (n : ℕ) := ∫ g : R.zeroGroup, b n g ∂μ
  have hm (n : ℕ) : 0 < m n := by
    have hc' : Continuous (fun g : R.zeroGroup => b n g) := (hc n).comp continuous_subtype_val
    exact integral_pos_of_integrable_nonneg_nonzero hc'
      (hc'.integrable_of_hasCompactSupport ((hcs n).comp_homeomorph (R.fullSliceEquiv h₀).toHomeomorph))
      (fun _ => hp n _) (x := 1) ((h1 n).trans_ne one_ne_zero)
  let f (n : ℕ) : TestFunction R 1 :=
    ⟨_, (TestFunction R 1).smul_mem ((m n : ℂ)⁻¹) (hb n)⟩
  have hf (n : ℕ) (g : G) : (f n).val g = (m n : ℂ)⁻¹ * b n g := rfl
  refine ⟨f, fun n => ?_, fun n => ?_, fun n k g => ?_, fun V hV => ?_⟩
  · simp_rw [hf, integral_const_mul, integral_complex_ofReal]
    exact inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hm n).ne')
  · simp_rw [hf, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (hm n), abs_of_nonneg (hp n _), integral_const_mul]
    exact inv_mul_cancel₀ (hm n).ne'
  · rw [hf, hf, hi]
  · let e := (R.fullSliceEquiv h₀).symm
    have he : e ⁻¹' V ∈ 𝓝 (1 : G) := e.continuous.continuousAt.preimage_mem_nhds
      hV
    filter_upwards [hU.eventually_subset he] with n hn g hg
    apply hn (hu n _)
    intro hz
    exact hg (by simp [hf, hz])

end Langlands.RealReductive.RealReductiveGroup
