import Langlands.Covering.KazhdanPatterson.KPRegularPowerDistribution
import Langlands.Covering.KazhdanPatterson.KPRegularStarContinuity

/-! # Evaluation of the star pullback on a local sheet -/

noncomputable section

namespace Langlands.KazhdanPatterson

open JacquetLanglands Filter HarmonicAnalysis MeasureTheory Set _root_.Topology
open NormalizedTwoCocycle.Extension (projection projection_inl inl inl_injective inl_mul_sectionMap)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ}
    (hn : (n : F) ≠ 0) (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

local notation "σ" => κ.pointwiseMul (determinantTwist H c)
local notation "S" => kpTwistedStarMap hn κ H c

/-- The lift ratio translates the corrected star of a root to the chosen lift. -/
theorem inl_mul_kpTwistedStarLiftRatio {x t : GeneralLinear r F} (h : t ^ n = x ^ n) :
    inl σ (kpTwistedStarLiftRatio hn κ H c x t) * S t = S x := by
  apply eq_mul_inv_iff_mul_eq.mp
  let y := S x * (S t)⁻¹
  have hy : y.right = 1 := by
    change projection σ y = 1
    rw [show y = S x * (S t)⁻¹ from rfl, map_mul, map_inv, projection_kpTwistedStarMap,
      projection_kpTwistedStarMap, h, mul_inv_cancel]
  change inl σ y.left = y
  conv_rhs => rw [← inl_mul_sectionMap σ y, hy]
  exact (mul_one _).symm

private theorem star_coefficient [Fintype (rootsOfUnity n F)]
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) {x t : GeneralLinear r F}
    (ht : t ^ n = x ^ n) (A : Set (σ).Extension) (hx : S x ∈ A) (hi : InjOn (projection σ) A) :
    (∑ a : rootsOfUnity n F, A.indicator (fun _ => (1 : ℂ)) (inl σ a * S t) * (ε.val a : ℂ)) =
      (ε.val (kpTwistedStarLiftRatio hn κ H c x t) : ℂ) := by
  classical
  have hr := inl_mul_kpTwistedStarLiftRatio hn κ H c ht
  rw [Finset.sum_eq_single (kpTwistedStarLiftRatio hn κ H c x t)]
  · rw [hr, indicator_of_mem hx, one_mul]
  · intro a _ ha
    have hne : inl σ a * S t ∉ A := by
      intro hm
      have he := hi hm hx (by rw [map_mul, projection_inl, one_mul,
        projection_kpTwistedStarMap, projection_kpTwistedStarMap, ht])
      exact ha (inl_injective σ (mul_right_cancel (he.trans hr.symm)))
    rw [indicator_of_notMem hne, zero_mul]
  · simp

/-- Near the chosen corrected star, the linear distribution evaluated on
pullbacks of compact open indicators has the Weyl-weighted root sum with
coefficient given by the corrected lift ratio. -/
def KPRegularStarDistributionStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {r n : ℕ} [Fintype (rootsOfUnity n F)] (hn : (n : F) ≠ 0)
    (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    let τ := κ.pointwiseMul (determinantTwist H c)
    ∀ D : LocalSplitData (projection τ),
    letI := D.topology
    ∀ [MeasurableSpace (GeneralLinear r F)] [BorelSpace (GeneralLinear r F)]
      (μ : Measure (GeneralLinear r F)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      (Θ : Distribution (GeneralLinear r F)) (b : GeneralLinear r F → ℂ)
      (x : GeneralLinear r F), IsRegularSemisimple (x ^ n) →
    (∀ t, t ^ n = x ^ n → HasLocalValue μ Θ t (b t)) →
    ∀ A : Set τ.Extension, IsClopen A → IsCompact A → kpTwistedStarMap hn κ H c x ∈ A →
      InjOn (projection τ) A → ∃ V ∈ 𝓝 (x ^ n),
    ∀ J : Set τ.Extension, IsOpen J → IsCompact J → J ⊆ A → projection τ '' J ⊆ V →
    ∀ f : SchwartzBruhat (GeneralLinear r F),
      (∀ z, f z = kpStarPullback hn κ H c ε (J.indicator (fun _ => (1 : ℂ))) z) →
    (kpWeylDiscriminantFactor (x ^ n) : ℂ) *
      (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r * Θ f =
      (μ.real (projection τ '' J) : ℂ) * ∑ᶠ (t : GeneralLinear r F) (_ : t ^ n = x ^ n),
        (kpWeylDiscriminantFactor t : ℂ) * b t * (ε.val (kpTwistedStarLiftRatio hn κ H c x t) : ℂ)

theorem kpRegularStarDistribution : KPRegularStarDistributionStatement := by
  intro F _ _ _ _ _ r n _ hn κ H c ε τ D
  let := D.topology
  have := D.isTopologicalGroup
  intro _ _ μ _ _ Θ b x hx hb A hA hAc hAx hi
  let g := Hecke.TestFunction.characteristic hA hAc
  let a (z : GeneralLinear r F) := ∑ u : rootsOfUnity n F,
    g (inl τ u * kpTwistedStarMap hn κ H c z) * (ε.val u : ℂ)
  have ha (t : GeneralLinear r F) (ht : t ^ n = x ^ n) : ∀ᶠ z in 𝓝 t, a z = a t := by
    have hs := kpRegularStarContinuity hn κ H c D t (by rw [ht]; exact hx)
    have he : ∀ᶠ z in 𝓝 t, ∀ u : rootsOfUnity n F,
        g (inl τ u * kpTwistedStarMap hn κ H c z) = g (inl τ u * kpTwistedStarMap hn κ H c t) := by
      refine eventually_all.mpr fun u => ?_
      have hc : ContinuousAt (fun z => inl τ u * kpTwistedStarMap hn κ H c z) t :=
        continuousAt_const.mul hs
      exact hc.eventually (g.locallyConstant.eventually_eq _)
    filter_upwards [he] with z hz
    exact Finset.sum_congr rfl fun u _ => congrArg (· * (ε.val u : ℂ)) (hz u)
  obtain ⟨V, hV, hv⟩ := kpRegularPowerDistribution hn (x ^ n) hx μ Θ a b ha hb
  refine ⟨V, hV, ?_⟩
  intro J hJ hJc hJA hJV f hf
  have test (z : GeneralLinear r F) : f z = (projection τ '' J).indicator
      (fun y => (kpWeylDiscriminantFactor y : ℂ) * a z / (kpWeylDiscriminantFactor z : ℂ)) (z ^ n) := by
    rw [hf, kpStarPullback]
    have hp (u : rootsOfUnity n F) : projection τ (inl τ u * kpTwistedStarMap hn κ H c z) = z ^ n := by
      rw [map_mul, projection_inl, one_mul, projection_kpTwistedStarMap]
    by_cases hz : z ^ n ∈ projection τ '' J
    · rw [indicator_of_mem hz]
      obtain ⟨w, hw, he⟩ := hz
      congr 2
      refine Finset.sum_congr rfl fun u _ => ?_
      by_cases hm : inl τ u * kpTwistedStarMap hn κ H c z ∈ A
      · have ht := hi hm (hJA hw) ((hp u).trans he.symm)
        rw [ht, indicator_of_mem hw, show g w = 1 from indicator_of_mem (hJA hw) _]
      · rw [indicator_of_notMem (mt (@hJA _) hm), show g _ = 0 from indicator_of_notMem hm _]
    · rw [indicator_of_notMem hz]
      have hzero (u : rootsOfUnity n F) : inl τ u * kpTwistedStarMap hn κ H c z ∉ J :=
        fun hm => hz ⟨_, hm, hp u⟩
      rw [Finset.sum_eq_zero, mul_zero, zero_div]
      intro u _
      rw [indicator_of_notMem (hzero u), zero_mul]
  rw [hv _ (D.isOpenMap_projection J hJ) (hJc.image D.continuous_projection) hJV f test]
  congr 1
  refine finsum_congr fun t => finsum_congr fun ht => ?_
  rw [show a t = _ from star_coefficient hn κ H c ε ht A hAx hi]

end Langlands.KazhdanPatterson
