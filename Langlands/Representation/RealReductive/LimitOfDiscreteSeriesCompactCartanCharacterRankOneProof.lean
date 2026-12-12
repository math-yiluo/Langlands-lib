import Langlands.Representation.RealReductive.CompactCartanRadialExpansion
import Langlands.Representation.RealReductive.CompactCartanSliceChamber
import Langlands.Representation.RealReductive.CompactCartanTensorExpansion
import Langlands.Representation.RealReductive.CompactCartanTranslationData
import Langlands.Representation.RealReductive.ConnectedCompactCartan
import Langlands.Representation.RealReductive.FullSliceLocalCharacterProjection
import Langlands.Representation.RealReductive.InducedCharacterFullLeviTrace
import Langlands.Representation.RealReductive.LimitOfDiscreteSeriesCartanNumeratorReductionProof

/-! # The compact Cartan character of a limit of discrete series in split rank at most one -/

noncomputable section

open Filter MeasureTheory Langlands.Analysis Langlands.Archimedean Langlands.Geometry.Manifold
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

set_option maxHeartbeats 1800000 in
/-- A central projector on the local tensor character retains the lowest-weight
trace term in each compact Weyl summand. -/
theorem RealReductiveGroup.isCompactCartanCharacterFormula_of_tensorGerms [ConnectedSpace G]
    {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {lam mu : 𝔱 →ₗ[ℝ] ℂ} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
    (h𝔱 : R.IsCompactCartan 𝔱) (hΔ : R.IsPositiveSystem 𝔱 Δ)
    (hlam : R.IsHarishChandraParameter 𝔱 lam) (hdom : R.IsDominant 𝔱 Δ lam)
    (hmu : R.IsDominant 𝔱 Δ mu) (hreg : R.IsRegularParameter 𝔱 (lam + mu))
    {F : HilbertRepresentation.{v, w} G} [FiniteDimensional ℂ F.Space]
    (D : R.FiniteDimensionalCartanTraceData 𝔱 F Δ (-mu))
    {Θπ Θδ : R.zeroGroup → ℂ} (hformula : R.IsDiscreteSeriesCharacterFormula 𝔱 (lam + mu) Θπ)
    (z : R.envelopingCenter) (hz : R.compactCartanCentralCharacter h𝔱 hΔ lam z = 1)
    (hψ : ∀ i, R.compactCartanCentralCharacter h𝔱 hΔ (D.tensorParameter lam i) ≠
        R.compactCartanCentralCharacter h𝔱 hΔ lam →
      R.compactCartanCentralCharacter h𝔱 hΔ (D.tensorParameter lam i) z = 0)
    (hlocal : ∀ g : R.zeroGroup, R.IsRegular (g : G) →
      ∃ f : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G,
        (f : G → ℂ) =ᶠ[𝓝 (g : G)] (fun x =>
          Θπ ((R.fullSliceEquiv (R.zeroGroup_eq_top_of_isCompactCartan h𝔱)).symm x) *
            Matrix.trace (F.finiteDimensionalMatrix x)) ∧
        IsConjugationInvariantNear (f : G → ℂ) (g : G) ∧
        rightEnvelopingEvaluation (g : G) f (R.expChartEnvelopingEquiv z.val) = Θδ g) :
    R.IsCompactCartanCharacterFormula 𝔱 lam Δ Θδ := by
  classical
  have hformula' := (R.isDiscreteSeriesCharacterFormula_iff 𝔱 (lam + mu) Θπ).mp hformula
  rw [R.positiveRootsOfForm_add_eq_of_dominant 𝔱 h𝔱 hΔ hdom hmu hreg] at hformula'
  obtain ⟨ξ, d, ζ, hξ, hdiff, hζ, hΘ⟩ := hformula'
  have hsystem := hΔ
  obtain ⟨X₀, hX₀, hΔX₀⟩ := hsystem
  obtain ⟨B⟩ := R.nonempty_compactCartanSliceBasis 𝔱 h𝔱 X₀ hX₀
  let χ₀ := R.compactCartanCentralCharacter h𝔱 hΔ lam
  let ι := Fin (Module.finrank ℂ F.Space)
  let ψ (i : ι) := R.compactCartanCentralCharacter h𝔱 hΔ (D.tensorParameter lam i)
  have hψlowest : ψ D.lowest z = 1 := by
    change R.compactCartanCentralCharacter h𝔱 hΔ (D.tensorParameter lam D.lowest) z = 1
    rw [D.tensorParameter_lowest]
    exact hz
  have hψzero (i : ι) (hi : i ≠ D.lowest) : ψ i z = 0 :=
    hψ i fun he => hi (D.eq_lowest_of_tensorCentralCharacter_eq h𝔱 hΔ
      (IsHarishChandraParameter.re_eq_zero R h𝔱 hlam) hdom he)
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
  obtain ⟨f, hfloc, hf, heval⟩ := hlocal g hb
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
    filter_upwards [hloc.eventually hfloc, hgerm] with y hy hy'
    exact hy.trans hy'
  have hr := B.rightEnvelopingEvaluation_mul_prod_negativeFactors h𝔱 hΔ hΔX₀ b hb f hf ν κ hexp
    z
  have hp := B.prod_negativeFactors_eq h𝔱 b (fun α => (ζ α b : ℂ))
    (fun α hα => hζ α (hΔX₀ ▸ hα) b)
  rw [heval, hp, ← hΔX₀] at hr
  change Θδ g * (∏ᶠ α ∈ Δ, (1 - (ζ α b : ℂ))) = _ at hr
  change Θδ g * (∏ᶠ α ∈ Δ, (1 - (ζ α b : ℂ))) = (-1 : ℂ) ^ q * ∑ᶠ w : W, d w * (ξ' w b : ℂ)
  rw [finsum_eq_sum_of_fintype]
  calc
    _ = ∑ j : W × ι, R.compactCartanCentralCharacter h𝔱 hΔ (ν j) z * κ j := hr
    _ = ∑ w : W, κ (w, D.lowest) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hcenter (i : ι) : R.compactCartanCentralCharacter h𝔱 hΔ (ν (w, i)) z = ψ i z := by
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

set_option maxHeartbeats 1200000 in
/-- The compact Cartan numerator for the regular character of a tensoring limit. -/
theorem RealReductiveGroup.IsLimitOfDiscreteSeries.compactCartanCharacter [ConnectedSpace G]
    {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {lam : 𝔱 →ₗ[ℝ] ℂ} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}
    {δ : HilbertRepresentation.{v, w} G} (hlim : R.IsLimitOfDiscreteSeries 𝔱 lam Δ δ)
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {χδ : R.splitComponent →* ℂˣ}
    {Θδ : R.zeroGroup → ℂ} (hΘδ : IsRegularCharacterFunction δ χδ μ Θδ) :
    R.IsCompactCartanCharacterFormula 𝔱 lam Δ Θδ := by
  classical
  obtain ⟨h𝔱, hlam, hΔ, hdom, mu, -, hmu, hreg, ms, bs, m, π, hdisc, F, hFD, hF,
    χ, hχ, ρδ, dδ, ρπ, dπ, ρF, dF, hHCδ, hHCπ, hHCF, ⟨f₀, hf₀, hw, hkill⟩, himage⟩ := hlim
  have hms : ms = borel R.zeroGroup := bs.measurable_eq
  subst ms
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : FiniteDimensional ℂ F.Space := hFD
  let : m.IsHaarMeasure := hdisc.2.2.2.1
  let h₀ := R.zeroGroup_eq_top_of_isCompactCartan h𝔱
  let hs := R.lieSplitComponent_eq_bot_of_isCompactCartan h𝔱
  have hunit : π.IsUnitary := fun g => hdisc.2.2.2.2.2.1.1 ((R.fullSliceEquiv h₀).symm g)
  obtain ⟨χπ, Θπ, hΘπ, hformula⟩ := hdisc.2.2.2.2.2.2
  have hΘπ' : IsRegularCharacterFunction π χπ μ Θπ := hΘπ.of_isHaarMeasure π
  have hw₀ : f₀ ∈ R.compactCartanWeightSpace dF (-mu) := R.mem_compactCartanWeightSpace.mpr hw
  obtain ⟨D⟩ := R.nonempty_finiteDimensionalCartanTraceData h𝔱 hΔ hF hHCF hf₀ hw₀ hkill
  let χ₀ := R.compactCartanCentralCharacter h𝔱 hΔ lam
  let ψ i := R.compactCartanCentralCharacter h𝔱 hΔ (D.tensorParameter lam i)
  have hχ₀ : χ = ⇑χ₀ := (R.isInfinitesimalCharacterOfParameter_iff_eq_compactCartanCentralCharacter
    h𝔱 hΔ lam χ).mp hχ
  rw [hχ₀] at himage
  obtain ⟨P⟩ := nonempty_tensoringCharacterProjector hdisc hHCδ hHCπ hHCF χ₀ ψ himage
  exact R.isCompactCartanCharacterFormula_of_tensorGerms h𝔱 hΔ hlam hdom hmu hreg D hformula
    P.centerElement P.character_eq_one P.comparison_eq_zero fun g hg =>
      P.exists_localCharacterTest hHCδ h₀ hs hΘδ hΘπ' hdisc.2.2.2.2.1 hunit hg

/-- The compact Cartan character formula on the identity component of the zero group
of a group of split rank at most one. -/
theorem limitOfDiscreteSeriesCompactCartanCharacterRankOne (R : RealReductiveGroup 𝔸 G) :
    LimitOfDiscreteSeriesCompactCartanCharacterRankOneStatement.{u, v, w} R := by
  intro _ _ hconnected 𝔱 lam Δ δ hlim μ χ Θ hμ hΘ
  let : ConnectedSpace _ := hconnected
  let : μ.IsHaarMeasure := hμ
  exact hlim.compactCartanCharacter hΘ

end Langlands.RealReductive
