import Langlands.Representation.RealReductive.TwistedOrbitalCommutatorStatement
import Langlands.Representation.RealReductive.KFiniteDistributionIntegralExchange
import Langlands.TraceFormula.TwistedOrbitClosedEmbedding

/-!
# Twisted orbital integrals vanish on twisted commutators: proof

This file proves `TwistedOrbitalCommutatorStatement R`. The orbit map `I_δ \ G → G`,
`x ↦ x⁻¹ δ θ(x)`, is a closed embedding when the twisted class is closed
(`isClosedEmbedding_twistedOrbitFunction_id`), so the push-forward `μ` of `ν` to `G` is finite on
compact sets, and the right invariance of `ν` makes `μ` invariant under `z ↦ g⁻¹ z θ(g)`.
With a smooth cutoff `χ` equal to `1` near `K`, the twisted commutator at `z` is the value at
`1` of `a` on `y ↦ Φ(z, y) = χ(y) (ψ(y⁻¹ z) − ψ(z θ(y)⁻¹))`, since `a` is local at `K`. The
integral exchange for `a` (`IsIntegralExchange.of_mem_kFiniteDistributionAlgebra`) moves the
integral over `μ` inside `a`, and `∫ Φ(z, y) dμ(z) = 0` for every `y` by the twisted invariance.
-/

noncomputable section

namespace Langlands.RealReductive

open Langlands.TraceFormula Langlands.QuotientIntegration Langlands.Analysis
  Langlands.LinearLieGroup MeasureTheory Set Filter
open scoped Manifold ContDiff Pointwise _root_.Topology

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace RealReductiveGroup

variable (R : RealReductiveGroup 𝔸 G)

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞

local notation "I" => 𝓘(ℝ, R.lieAlgebra)

/-- A smooth compactly supported real function on `G` equal to `1` on an open neighbourhood
of `K`. -/
theorem exists_smooth_cutoff_maximalCompact :
    ∃ χ : G → ℝ, ContMDiff I 𝓘(ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      ∃ U : Set G, IsOpen U ∧ (R.maximalCompact : Set G) ⊆ U ∧ ∀ x ∈ U, χ x = 1 := by
  have : T2Space G := R.isEmbedding.t2Space
  have : SecondCountableTopology G := R.secondCountableTopology
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  obtain ⟨t, ht, hKt⟩ := exists_compact_superset R.isMaximalCompact.1
  obtain ⟨χ, h1, h0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior I (n := ⊤)
    R.isMaximalCompact.1.isClosed hKt
  obtain ⟨U, hU, hKU, hχU⟩ := mem_nhdsSet_iff_exists.mp h1
  exact ⟨χ, χ.contMDiff, HasCompactSupport.intro ht h0, U, hU, hKU, fun x hx => hχU hx⟩

/-- **Locality at `1`.** An operator that enlarges topological supports at most by right
multiplication by `K` takes the same value at `1` on two test functions that agree on an open
neighbourhood of `K`. -/
theorem testApply_one_eq_of_eqOn {T : Module.End ℂ R.smoothTestFunctions}
    (hT : ∀ f : R.smoothTestFunctions,
      tsupport (T f : G → ℂ) ⊆ tsupport (f : G → ℂ) * (R.maximalCompact : Set G))
    {f g : G → ℂ} (hf : f ∈ R.smoothTestFunctions) (hg : g ∈ R.smoothTestFunctions)
    {U : Set G} (hU : IsOpen U) (hKU : (R.maximalCompact : Set G) ⊆ U) (hfg : EqOn f g U) :
    R.testApply T f 1 = R.testApply T g 1 := by
  have hd : f - g ∈ R.smoothTestFunctions := R.smoothTestFunctions.sub_mem hf hg
  have hsupp : tsupport (f - g) ⊆ Uᶜ :=
    closure_minimal (fun x hx hxU => hx (by simp [hfg hxU])) hU.isClosed_compl
  have h1 : (1 : G) ∉ tsupport (T ⟨f - g, hd⟩ : G → ℂ) := by
    intro h
    obtain ⟨a, ha, k, hk, he⟩ := hT ⟨f - g, hd⟩ h
    have he' : a * k = 1 := he
    have haU : a ∈ U := by
      rw [eq_inv_of_mul_eq_one_left he']
      exact hKU (R.maximalCompact.inv_mem hk)
    exact hsupp ha haU
  have h3 : R.testApply T (f - g) 1 = 0 := by
    rw [R.testApply_of_mem T hd]
    exact image_eq_zero_of_notMem_tsupport h1
  rw [R.testApply_sub T hf hg] at h3
  exact sub_eq_zero.mp h3

/-- **Twisted orbital integrals vanish on twisted commutators** (design item S11.0a). -/
theorem twistedOrbitalCommutatorStatement : TwistedOrbitalCommutatorStatement R := by
  intro θ δ hcl ν hν hinv a ψ hψ
  have : T2Space G := R.isEmbedding.t2Space
  have : SecondCountableTopology G := R.secondCountableTopology
  have : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace (LeftQuotient (twistedCentralizer θ.toMulEquiv δ)) := borel _
  have : BorelSpace (LeftQuotient (twistedCentralizer θ.toMulEquiv δ)) := ⟨rfl⟩
  -- The orbit map `I_δ \ G → G` is a closed embedding.
  have hθc : Continuous θ.toMulEquiv := θ.toHomeomorph.continuous
  have hrange : IsClosed (Set.range fun x : G => twistedConj θ.toMulEquiv x δ) := by
    convert hcl using 1
    ext δ'
    simp [mem_twistedClass, twistedConj]
  have hemb := isClosedEmbedding_twistedOrbitFunction_id θ.toMulEquiv hθc δ hrange
  have horb : Measurable (twistedOrbitFunction θ.toMulEquiv δ (id : G → G)) :=
    hemb.continuous.measurable
  -- The push-forward of `ν` to `G`.
  let μ : Measure G := ν.map (twistedOrbitFunction θ.toMulEquiv δ id)
  have : IsFiniteMeasureOnCompacts μ := ⟨fun C hC => by
    simp only [μ]
    rw [Measure.map_apply horb hC.measurableSet]
    exact (hemb.isCompact_preimage hC).measure_lt_top⟩
  have hmap : ∀ F : G → ℂ, Continuous F →
      ∫ q, twistedOrbitFunction θ.toMulEquiv δ F q ∂ν = ∫ z, F z ∂μ := by
    intro F hF
    simp only [μ]
    rw [integral_map horb.aemeasurable hF.aestronglyMeasurable]
    congr 1
    funext q
    induction q using Quotient.inductionOn
    rfl
  -- `μ` is invariant under the twisted conjugations `z ↦ g⁻¹ z θ(g)`.
  have hinvμ : ∀ F : G → ℂ, Continuous F → ∀ g : G,
      ∫ z, F (g⁻¹ * z * θ.toMulEquiv g) ∂μ = ∫ z, F z ∂μ := by
    intro F hF g
    simp only [μ]
    have hc : Continuous (fun z => F (g⁻¹ * z * θ.toMulEquiv g)) :=
      hF.comp ((continuous_const.mul continuous_id).mul continuous_const)
    rw [integral_map horb.aemeasurable hc.aestronglyMeasurable,
      integral_map horb.aemeasurable hF.aestronglyMeasurable]
    have hr : ∀ q, g⁻¹ * twistedOrbitFunction θ.toMulEquiv δ id q * θ.toMulEquiv g =
        twistedOrbitFunction θ.toMulEquiv δ id
          (rightTranslate (twistedCentralizer θ.toMulEquiv δ) g q) := by
      intro q
      induction q using Quotient.inductionOn with
      | h x => simp [map_mul, mul_assoc]
    simp_rw [hr]
    exact (hinv g).integral_comp (rightTranslate _ g).measurableEmbedding
      (fun q => F (twistedOrbitFunction θ.toMulEquiv δ id q))
  -- The operator `a` exchanges with integrals against `μ`.
  have hexch : IsIntegralExchange μ (a : Module.End ℂ R.smoothTestFunctions) :=
    IsIntegralExchange.of_mem_kFiniteDistributionAlgebra a.2
  -- The cutoff and the product test function.
  obtain ⟨χ, hχ, hχc, U, hU, hKU, hχU⟩ := R.exists_smooth_cutoff_maximalCompact
  have hψc : Continuous ψ := hψ.1.continuous
  let Φ : G × G → ℂ := fun p =>
    χ p.2 • (ψ (p.2⁻¹ * p.1) - ψ (p.1 * (θ.toMulEquiv p.2)⁻¹))
  have hΦ : R.IsProductTest Φ := by
    refine ⟨?_, ?_⟩
    · exact (hχ.comp contMDiff_snd).smul
        ((hψ.1.comp (((contMDiff_inv I ∞).comp contMDiff_snd).mul contMDiff_fst)).sub
          (hψ.1.comp (contMDiff_fst.mul
            ((contMDiff_inv I ∞).comp (θ.contMDiff_toFun.comp contMDiff_snd)))))
    · refine HasCompactSupport.intro
        (((hχc.isCompact.mul hψ.2.isCompact).union
          (hψ.2.isCompact.mul (hχc.isCompact.image hθc))).prod hχc.isCompact) (fun p hp => ?_)
      by_cases hy : p.2 ∈ tsupport χ
      · have h1 : ψ (p.2⁻¹ * p.1) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
          hp ⟨Or.inl ⟨p.2, hy, _, h, by simp⟩, hy⟩
        have h2 : ψ (p.1 * (θ.toMulEquiv p.2)⁻¹) = 0 := image_eq_zero_of_notMem_tsupport fun h =>
          hp ⟨Or.inr ⟨_, h, _, ⟨p.2, hy, rfl⟩, by simp⟩, hy⟩
        simp [Φ, h1, h2]
      · simp [Φ, image_eq_zero_of_notMem_tsupport hy]
  -- Locality: the twisted commutator is the value at `1` of `a` on the slices of `Φ`.
  have hloc : ∀ z, (R.leftConvolution a ψ - R.rightConvolution ψ (θ.distributionTransport a)) z =
      R.testApply a (fun y => Φ (z, y)) 1 := by
    intro z
    have hf₁ : (fun y => ψ (y⁻¹ * z)) ∈ R.smoothTestFunctions :=
      R.comp_mem_smoothTestFunctions hψ ((Homeomorph.inv G).trans (Homeomorph.mulRight z))
        ((contMDiff_inv I ∞).mul contMDiff_const)
    have hf₂ : (fun y => ψ (z * y⁻¹)) ∈ R.smoothTestFunctions :=
      R.comp_mem_smoothTestFunctions hψ ((Homeomorph.inv G).trans (Homeomorph.mulLeft z))
        (contMDiff_const.mul (contMDiff_inv I ∞))
    have hf₂' : (fun y => ψ (z * (θ.toMulEquiv y)⁻¹)) ∈ R.smoothTestFunctions :=
      R.comp_mem_smoothTestFunctions hf₂ θ.toHomeomorph θ.contMDiff_toFun
    have e1 : R.leftConvolution a ψ z = R.testApply a (fun y => ψ (y⁻¹ * z)) 1 :=
      R.distributionPairing_eq_testApply _ _
    have e2 : R.rightConvolution ψ (θ.distributionTransport a) z =
        R.testApply a (fun y => ψ (z * (θ.toMulEquiv y)⁻¹)) 1 := by
      rw [rightConvolution, distributionPairing_eq_testApply]
      change R.testApply (θ.transport a) _ 1 = _
      rw [R.testApply_transport θ _ hf₂, map_one]
      rfl
    have hsub := congrFun (R.testApply_sub (a : Module.End ℂ R.smoothTestFunctions) hf₁ hf₂') 1
    rw [Pi.sub_apply] at hsub
    rw [Pi.sub_apply, e1, e2, ← hsub]
    exact R.testApply_one_eq_of_eqOn hexch.tsupport_subset
      (R.smoothTestFunctions.sub_mem hf₁ hf₂') (hΦ.slice_mem z) hU hKU
      (fun y hy => by simp [Φ, hχU y hy])
  -- The integral of `Φ` in the first variable vanishes, by twisted invariance.
  have hzero : (fun y => ∫ z, Φ (z, y) ∂μ) = 0 := by
    funext y
    have hc1 : Continuous (fun z => ψ (y⁻¹ * z)) := hψc.comp (continuous_const.mul continuous_id)
    have hc2 : Continuous (fun z => ψ (z * (θ.toMulEquiv y)⁻¹)) :=
      hψc.comp (continuous_id.mul continuous_const)
    have hi1 : Integrable (fun z => ψ (y⁻¹ * z)) μ :=
      hc1.integrable_of_hasCompactSupport (hψ.2.comp_homeomorph (Homeomorph.mulLeft y⁻¹))
    have hi2 : Integrable (fun z => ψ (z * (θ.toMulEquiv y)⁻¹)) μ :=
      hc2.integrable_of_hasCompactSupport (hψ.2.comp_homeomorph (Homeomorph.mulRight _))
    have hinv' := hinvμ (fun w => ψ (w * (θ.toMulEquiv y)⁻¹)) hc2 y
    simp only [mul_inv_cancel_right] at hinv'
    simp only [Φ, Pi.zero_apply]
    rw [integral_smul, integral_sub hi1 hi2, hinv', sub_self, smul_zero]
  have hcont : Continuous (fun z => R.testApply a (fun y => Φ (z, y)) 1) :=
    (hexch.isProductTest hΦ).continuous.comp (continuous_id.prodMk continuous_const)
  have hF : R.leftConvolution a ψ - R.rightConvolution ψ (θ.distributionTransport a) =
      fun z => R.testApply a (fun y => Φ (z, y)) 1 := funext hloc
  rw [twistedOrbitalIntegral, hF, hmap _ hcont, hexch.integral_eq hΦ 1, hzero,
    R.testApply_of_mem _ R.smoothTestFunctions.zero_mem]
  have h0 : (⟨0, R.smoothTestFunctions.zero_mem⟩ : R.smoothTestFunctions) = 0 := rfl
  rw [h0, map_zero]
  rfl

end RealReductiveGroup

end Langlands.RealReductive
