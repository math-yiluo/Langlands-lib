import Langlands.Representation.RealReductive.CompactCartanRadialExpansion
import Langlands.Representation.RealReductive.CompactCartanSliceChamber
import Langlands.Representation.RealReductive.CompactCartanTensorExpansion
import Langlands.Representation.RealReductive.CompactCartanTranslationData
import Langlands.Representation.RealReductive.ConnectedCompactCartan
import Langlands.Representation.RealReductive.FullSliceLocalCharacterProjection
import Langlands.Representation.RealReductive.LimitLocalTraceDensity
import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesCartanNumeratorReductionStatement

/-! # The compact Cartan formula for a local trace density of a limit of discrete series -/

noncomputable section

open Filter MeasureTheory Langlands.Analysis.OperatorIdeals Langlands.Archimedean Langlands.Geometry.Manifold
open scoped BigOperators ContDiff Manifold TensorProduct Topology Langlands.RealReductive

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

open RealReductiveGroup

/-- A local regular trace density with the character formula on a compact Cartan. -/
def RealReductiveGroup.IsCompactCartanLocalTraceDensity (𝔱 : LieSubalgebra ℝ R.lieAlgebra)
    (lam : 𝔱 →ₗ[ℝ] ℂ) (Δ : Set (𝔱 →ₗ[ℝ] ℂ)) (δ : HilbertRepresentation.{v, w} G)
    (χ : R.splitComponent →* ℂˣ) (μ : Measure R.zeroGroup) (Θ : G → ℂ) : Prop :=
  IsLocalRegularTraceDensity δ χ μ Θ ∧
    R.IsCompactCartanCharacterFormula 𝔱 lam Δ (Θ ∘ Subtype.val)

set_option maxHeartbeats 1800000 in
/-- A trace-class limit of discrete series on a connected group admits a local regular trace
density whose restriction to the compact Cartan has the alternating character formula. -/
theorem RealReductiveGroup.IsLimitOfDiscreteSeries.exists_compactCartanLocalTraceDensity
    [ConnectedSpace G] {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {lam : 𝔱 →ₗ[ℝ] ℂ}
    {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} {δ : HilbertRepresentation.{v, w} G}
    (hlim : R.IsLimitOfDiscreteSeries 𝔱 lam Δ δ)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {χ : R.splitComponent →* ℂˣ}
    (hTrace : ∀ f : TestFunction R χ, IsTraceClass (integratedOperator δ μ f)) :
    ∃ Θ : G → ℂ, R.IsCompactCartanLocalTraceDensity 𝔱 lam Δ δ χ μ Θ := by
  classical
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  have h𝔱 := hlim.1
  have hlam := hlim.2.1
  have hΔ := hlim.2.2.1
  have hdom := hlim.2.2.2.1
  let h₀ := R.zeroGroup_eq_top_of_isCompactCartan h𝔱
  let hs := R.lieSplitComponent_eq_bot_of_isCompactCartan h𝔱
  obtain ⟨mu, π, F, hFD, Θπ, ρF, dF, _, hmu, hreg, hΘπ, hformula, hF, hHCF,
    ⟨f₀, hf₀, hw, hkill⟩, hproject⟩ :=
    R.exists_limitLocalRegularTraceDensity R.isInnerType_of_connectedSpace h𝔱 hΔ hlim hTrace
  let : FiniteDimensional ℂ F.Space := hFD
  have hformula' := (R.isDiscreteSeriesCharacterFormula_iff 𝔱 (lam + mu) Θπ).mp hformula
  rw [R.positiveRootsOfForm_add_eq_of_dominant 𝔱 h𝔱 hΔ hdom hmu hreg] at hformula'
  obtain ⟨ξ, d, ζ, hξ, hdiff, hζ, hΘ⟩ := hformula'
  have hw₀ : f₀ ∈ R.compactCartanWeightSpace dF (-mu) := by
    apply R.mem_compactCartanWeightSpace.mpr
    intro X
    exact hw X
  obtain ⟨D⟩ := R.nonempty_finiteDimensionalCartanTraceData h𝔱 hΔ hF hHCF hf₀ hw₀ hkill
  have hsystem := hΔ
  obtain ⟨X₀, hX₀, hΔX₀⟩ := hsystem
  obtain ⟨B⟩ := R.nonempty_compactCartanSliceBasis 𝔱 h𝔱 X₀ hX₀
  let ι := Fin (Module.finrank ℂ F.Space)
  let ψ (i : ι) := R.compactCartanCentralCharacter h𝔱 hΔ (D.tensorParameter lam i)
  obtain ⟨z, Θ, hz, hzcomparison, hΘlocal, hderivative⟩ := hproject ψ
  have hψlowest : ψ D.lowest z = 1 := by
    change R.compactCartanCentralCharacter h𝔱 hΔ (D.tensorParameter lam D.lowest) z = 1
    rwa [D.tensorParameter_lowest]
  have hψzero (i : ι) (hi : i ≠ D.lowest) : ψ i z = 0 :=
    hzcomparison i fun he => hi (D.eq_lowest_of_tensorCentralCharacter_eq h𝔱 hΔ
      (IsHarishChandraParameter.re_eq_zero R h𝔱 hlam) hdom he)
  refine ⟨Θ, hΘlocal, ?_⟩
  let η := D.lowestCharacter⁻¹
  have hη : Continuous η := D.continuous_lowestCharacter.inv
  have hηdiff : R.IsCharacterDifferential 𝔱 η mu := by
    intro X c hc
    change (↑((D.lowestCharacter c)⁻¹) : ℂ) = _
    rw [Units.val_inv_eq_inv_val, D.differential_lowestCharacter X c hc, ← Complex.exp_neg]
    simp
  obtain ⟨ξ', hξ', hξ'cont, hξ'diff⟩ := R.translate_compactCartanNumeratorCharacter 𝔱 Δ hξ hη hηdiff
    (fun n hn => (hdiff n ((compactCartanCharacterData R 𝔱 h𝔱).2.1 n n.property) hn).1)
  refine ⟨ξ', d, ζ, hξ'cont, fun n hn hn' => ⟨hξ'diff n hn', (hdiff n hn hn').2⟩, hζ, ?_⟩
  intro g hg hb
  let b : R.compactCartanSubgroup 𝔱 := ⟨g, hg⟩
  let W := R.compactWeylGroup 𝔱
  let N := weylNormalizer (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup 𝔱)
  let : Finite W := R.finite_compactWeylGroup_of_isCompactCartan h𝔱
  let : Fintype W := Fintype.ofFinite W
  let n (w : W) : N := w.out
  have hn_rep (w : W) : (QuotientGroup.mk (n w) : W) = w := Quotient.out_eq' w
  let hn (w : W) := R.conjSubalgebra_eq_of_compactCartanWeylNormalizer h𝔱 (n w)
  have hdiff' (w : W) : R.IsCharacterDifferential 𝔱 (ξ w)
      (R.cartanConjForms (hn w) (lam + mu) - rho Δ) := by
    have hfor := (compactCartanCharacterData R 𝔱 h𝔱).2.1 (n w) (n w).property
    have hinv : ∀ X ∈ 𝔱, R.adjoint (n w : G)⁻¹ X ∈ 𝔱 :=
      (compactCartanCharacterData R 𝔱 h𝔱).2.1 ((n w)⁻¹ : N) ((n w)⁻¹ : N).property
    have h := (hdiff (n w) hfor hinv).1
    rwa [hn_rep w, R.weylAct_eq_cartanConjForms hinv (hn w) (lam + mu)] at h
  obtain ⟨U, hbU, hU, f, hfU, hderiv⟩ := hderivative (b : G) hb
  let θ (g : R.zeroGroup) := Θπ g * Matrix.trace (F.finiteDimensionalMatrix (g : G))
  have hfθ : Set.EqOn (f : G → ℂ) (θ ∘ (R.fullSliceEquiv h₀).symm) U := by
    intro x hx
    have he : ((R.fullSliceEquiv h₀).symm x : G) = x := (R.fullSliceEquiv h₀).apply_symm_apply x
    simpa only [he, θ, Function.comp_apply] using hfU ((R.fullSliceEquiv h₀).symm x) (he.symm ▸ hx)
  let t : FullSliceCharacterTest h₀ θ (b : G) := ⟨U, hbU, hU, f, hfθ⟩
  have hTensor := R.isRegularCharacterFunction_tensorFiniteDimensional F h₀ hs hΘπ
  have hf := t.isConjugationInvariantNear (hs := hs) hTensor
  have heval : rightEnvelopingEvaluation (b : G) f (R.expChartEnvelopingEquiv z.val) = Θ (b : G) := by
    exact (hderiv hbU).symm
  let ν (j : W × ι) := R.cartanConjForms (hn j.1) (D.tensorParameter lam j.2)
  let q := (Module.finrank ℝ R.pSpace - Module.finrank ℝ R.lieSplitComponent) / 2
  let κ (j : W × ι) := (-1 : ℂ) ^ q * d j.1 * (ξ j.1 b : ℂ) *
    D.coefficient ((n j.1 : G)⁻¹ * (b : G) * (n j.1 : G)) j.2
  have hloc : Tendsto (fun y : 𝔱 => (b : G) * R.cartanSlice 𝔱 y) (𝓝 0) (𝓝 (b : G)) := by
    have hc : Continuous (fun y : 𝔱 => (b : G) * R.cartanSlice 𝔱 y) :=
      continuous_const.mul (R.contMDiff_cartanSlice 𝔱).continuous
    simpa only [R.cartanSlice_zero, mul_one] using (hc.continuousAt (x := (0 : 𝔱))).tendsto
  have hgerm := D.character_mul_trace_cartanExpansion h𝔱 B hΔX₀ lam b hb n hn Θπ ξ d ζ hdiff' hζ hΘ
  have hexp : ∀ᶠ y in 𝓝 (0 : 𝔱), (f : G → ℂ) ((b : G) * R.cartanSlice 𝔱 y) =
      ∑ j, Langlands.Analysis.SmoothCartesianGerm.geometricExponential
        ((R.cartanSliceForm 𝔱 (ν j - rho Δ)).comp (R.cartanSliceEquiv 𝔱).toLinearEquiv.toLinearMap)
        (cartanSliceRootForm B.basis (R.cartanSliceEquiv 𝔱).toLinearEquiv)
        (fun i => B.adjointEigenvalue h𝔱 b i) (κ j) y := by
    filter_upwards [hloc.eventually (U.isOpen.mem_nhds hbU), hgerm] with y hy hy'
    exact (hfθ hy).trans hy'
  have hr := B.rightEnvelopingEvaluation_mul_prod_negativeFactors h𝔱 hΔ hΔX₀ b hb f hf ν κ hexp
    z
  have hp := B.prod_negativeFactors_eq h𝔱 b (fun α => (ζ α b : ℂ))
    (fun α hα => hζ α (hΔX₀ ▸ hα) b)
  rw [heval, hp, ← hΔX₀] at hr
  change Θ (g : G) * (∏ᶠ α ∈ Δ, (1 - (ζ α b : ℂ))) = _ at hr
  change Θ (g : G) * (∏ᶠ α ∈ Δ, (1 - (ζ α b : ℂ))) = (-1 : ℂ) ^ q * ∑ᶠ w : W, d w * (ξ' w b : ℂ)
  rw [finsum_eq_sum_of_fintype]
  calc
    _ = ∑ j : W × ι, R.compactCartanCentralCharacter h𝔱 hΔ (ν j) z * κ j := hr
    _ = ∑ w : W, κ (w, D.lowest) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hcenter (i : ι) : R.compactCartanCentralCharacter h𝔱 hΔ (ν (w, i)) z =
          ψ i z := by
        change R.compactCartanCentralCharacter h𝔱 hΔ
          (R.cartanConjForms (hn w) (D.tensorParameter lam i)) z = _
        rw [R.compactCartanCentralCharacter_cartanConjForms R.isInnerType_of_connectedSpace h𝔱 hΔ (hn w)]
      simp only [hcenter]
      rw [Finset.sum_eq_single D.lowest]
      · rw [hψlowest, one_mul]
      · intro i _ hi
        rw [hψzero i hi, zero_mul]
      · simp
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      let c := R.compactWeylConjugation 𝔱 w⁻¹ b
      have hw : (QuotientGroup.mk (n w)⁻¹ : W) = w⁻¹ := by rw [QuotientGroup.mk_inv, hn_rep w]
      have hc := R.compactWeylConjugation_mk 𝔱 (n w)⁻¹ b
      rw [hw] at hc
      have hcoe : (c : G) = (n w : G)⁻¹ * (b : G) * (n w : G) := by
        simpa only [Subgroup.coe_inv, inv_inv] using hc
      change (-1 : ℂ) ^ q * d w * (ξ w b : ℂ) * D.coefficient ((n w : G)⁻¹ * (b : G) * (n w : G)) D.lowest = _
      rw [← hcoe, D.coefficient_lowest, hξ', Units.val_mul]
      change _ = (-1 : ℂ) ^ q * (d w * ((ξ w b : ℂ) * (↑(((D.lowestCharacter c)⁻¹)⁻¹) : ℂ)))
      rw [inv_inv]
      ring

end Langlands.RealReductive
