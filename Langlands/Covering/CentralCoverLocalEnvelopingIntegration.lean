import Langlands.Covering.CentralCoverSliceLocality
import Langlands.Global.InfiniteAdelicIntegrationByParts
import Langlands.Global.InfiniteAdelicRestrictionSmooth

/-! Local weak integration of the archimedean enveloping equation. -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Set Function
open scoped CategoryTheory.MonObj ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Geometry.Manifold

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "H" => InfiniteAdelicGroupPoints F G
local notation "S" => InfinitePlotSmoothFunctions F G
local notation "S₀" => compactPlotSmoothFunctions F G
local notation "act" => plotSmoothEnvelopingAction F G hsmooth hcalc
local notation "M" => (𝓘(ℝ, smoothModel F d))

include hsmooth in
private theorem exists_plotSmooth_eq_one {U K : Set H} (hU : IsOpen U) (hK : IsClosed K) (hKU : K ⊆ U) :
    ∃ b : S, support b.val = U ∧ ∀ x ∈ K, b.val x = 1 := by
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : Smooth G.X.hom := hsmooth.smooth
  let : SecondCountableTopology (NumberField.InfiniteAdeleRing F) :=
    inferInstanceAs (SecondCountableTopology ((w : NumberField.InfinitePlace F) → w.Completion))
  let : SecondCountableTopology H :=
    G.affinePointsSecondCountableTopology (CommAlgCat.of F (NumberField.InfiniteAdeleRing F))
  obtain ⟨b, hb, -, hbs, hb₁⟩ := exists_contMDiff_support_eq_eq_one_iff
    (I := M) (n := (⊤ : ℕ∞)) hU hK hKU
  let f (x : H) : ℂ := b x
  have hf : f ∈ S := (isPlotSmooth_iff_contMDiff F G hsmooth f).mpr
    (Complex.ofRealCLM.contDiff.contMDiff.comp hb)
  refine ⟨⟨f, hf⟩, ?_, fun x hx => ?_⟩
  · rwa [show support f = support b from Set.ext fun x => Complex.ofReal_ne_zero]
  · change (b x : ℂ) = 1
    rw [(hb₁ x).mp hx, Complex.ofReal_one]

/-- The transpose under right Haar integration preserves the topological support of a test. -/
theorem exists_envelopingAction_transpose_tsupport
    (measure : Measure H) [measure.IsMulRightInvariant] [IsFiniteMeasureOnCompacts measure]
    [measure.IsOpenPosMeasure] (D : AdelicEnvelopingAlgebra F G hsmooth) :
    ∃ T : S₀ → S₀, (∀ ψ, tsupport (T ψ).val.val ⊆ tsupport ψ.val.val) ∧
      ∀ (f : S) (ψ : S₀), ∫ x, (act D f).val x * ψ.val.val x ∂measure =
        ∫ x, f.val x * (T ψ).val.val x ∂measure := by
  obtain ⟨T, hT⟩ := exists_envelopingAction_transpose F G hsmooth hcalc measure D
  refine ⟨T, fun ψ => ?_, hT⟩
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hx₀
  let U := (tsupport ψ.val.val)ᶜ
  have hU : IsOpen U := (isClosed_tsupport _).isOpen_compl
  obtain ⟨b, hb, hbx⟩ := exists_plotSmooth_eq_one hsmooth hU isClosed_singleton
    (Set.singleton_subset_iff.mpr hx₀)
  have heq : (fun y => b.val y * (T ψ).val.val y) = 0 := by
    apply eq_zero_of_forall_integral_compactPlotSmooth F G hsmooth measure
      ((continuous_of_mem_infinitePlotSmoothFunctions hsmooth b.property).mul
        (continuous_of_mem_infinitePlotSmoothFunctions hsmooth (T ψ).val.property))
    intro τ
    let f : S := ⟨fun y => b.val y * τ.val.val y, mul_mem_infinitePlotSmoothFunctions b.property τ.val.property⟩
    have hz (y : H) (hy : ψ.val.val y ≠ 0) : (act D f).val y = 0 := by
      have hyNear : {z | ψ.val.val z ≠ 0} ∈ 𝓝 y :=
        (isOpen_ne_fun (continuous_of_mem_infinitePlotSmoothFunctions hsmooth ψ.val.property)
          continuous_const).mem_nhds hy
      have hf : f.val =ᶠ[𝓝 y] (0 : S).val := by
        filter_upwards [hyNear] with z hz
        have hz' : b.val z = 0 := notMem_support.mp (fun h => by
          have hmem : z ∈ U := by rwa [← hb]
          exact hmem (subset_tsupport _ hz))
        change b.val z * τ.val.val z = 0
        rw [hz', zero_mul]
      have ha := (plotSmoothEnvelopingAction_eventuallyEq hcalc D hf).eq_of_nhds
      simpa only [map_zero, Submodule.coe_zero, Pi.zero_apply] using ha
    calc (∫ y, b.val y * (T ψ).val.val y * τ.val.val y ∂measure) =
        ∫ y, f.val y * (T ψ).val.val y ∂measure := by
          congr 1
          funext y
          change _ = (b.val y * τ.val.val y) * (T ψ).val.val y
          ring
      _ = ∫ y, (act D f).val y * ψ.val.val y ∂measure := (hT f ψ).symm
      _ = 0 := integral_eq_zero_of_ae (Eventually.of_forall fun y => by
        change (act D f).val y * ψ.val.val y = 0
        by_cases hy : ψ.val.val y = 0
        · rw [hy, mul_zero]
        · rw [hz y hy, zero_mul])
  have hxz := congrFun heq x
  change b.val x * (T ψ).val.val x = 0 at hxz
  rw [hbx x (mem_singleton x), one_mul] at hxz
  exact hx hxz

/-- A smooth function locally given by quotient integrals satisfies an enveloping
operator if every integrand satisfies it locally and the integrations are absolutely
convergent against compactly supported tests. -/
def CoverLocalEnvelopingIntegrationStatement : Prop :=
  ∀ (ν : Measure H) [ν.IsMulRightInvariant] [IsFiniteMeasureOnCompacts ν]
    [ν.IsOpenPosMeasure] [SFinite ν]
    (Ω : Type v) [MeasurableSpace Ω] (measure : Measure Ω) [SFinite measure]
    (D : AdelicEnvelopingAlgebra F G hsmooth) (O : Set H), IsOpen O →
    ∀ (f : S) (Φ : Ω → H → ℂ),
      (∀ x ∈ O, f.val x = ∫ r, Φ r x ∂measure) →
      (∀ r, ∀ x ∈ O, ∃ h : S, Φ r =ᶠ[𝓝 x] h.val ∧ (act D h).val x = 0) →
      (∀ ψ : S₀, tsupport ψ.val.val ⊆ O →
        Integrable (fun z : H × Ω => Φ z.2 z.1 * ψ.val.val z.1) (ν.prod measure)) →
      ∀ x ∈ O, (act D f).val x = 0

set_option maxHeartbeats 2600000 in
theorem coverLocalEnvelopingIntegration : CoverLocalEnvelopingIntegrationStatement.{u,v} hsmooth hcalc := by
  intro ν _ _ _ _ Ω _ measure _ D O hO f Φ hRep hFib hProd x hx
  let := fun w : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F w
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : Smooth G.X.hom := hsmooth.smooth
  obtain ⟨T, hTs, hT⟩ := exists_envelopingAction_transpose_tsupport hsmooth hcalc ν D
  obtain ⟨C₂, hx₂, hC₂O, hC₂⟩ := local_compact_nhds (hO.mem_nhds hx)
  obtain ⟨C₁, hx₁, hC₁₂, hC₁⟩ := local_compact_nhds (interior_mem_nhds.mpr hx₂)
  obtain ⟨b, hb, hbx⟩ := exists_plotSmooth_eq_one hsmooth isOpen_interior isClosed_singleton
    (Set.singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr hx₁))
  obtain ⟨cutoff, hcutoff, hOne⟩ := exists_plotSmooth_eq_one hsmooth isOpen_interior hC₁.isClosed hC₁₂
  have hCut (y : H) (hy : y ∉ O) : cutoff.val =ᶠ[𝓝 y] (0 : H → ℂ) := by
    have hts : tsupport cutoff.val ⊆ C₂ := by
      rw [tsupport, hcutoff]
      exact closure_minimal interior_subset hC₂.isClosed
    filter_upwards [(isClosed_tsupport cutoff.val).isOpen_compl.mem_nhds (fun hz => hy (hC₂O (hts hz)))] with z hz
    exact image_eq_zero_of_notMem_tsupport hz
  let χ (r : Ω) (y : H) := cutoff.val y * Φ r y
  have hχ (r : Ω) : χ r ∈ S := by
    apply (isPlotSmooth_iff_contMDiff F G hsmooth _).mpr
    intro y
    by_cases hy : y ∈ O
    · obtain ⟨g, hg, _⟩ := hFib r y hy
      have hc := (isPlotSmooth_iff_contMDiff F G hsmooth (fun z => cutoff.val z * g.val z)).mp
        (mul_mem_infinitePlotSmoothFunctions cutoff.property g.property)
      apply (hc y).congr_of_eventuallyEq
      exact Filter.EventuallyEq.rfl.mul hg
    · apply (contMDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq
      filter_upwards [hCut y hy] with z hz
      simp only [χ, hz, Pi.zero_apply, zero_mul]
  have hEq : (fun y => b.val y * (act D f).val y) = 0 := by
    apply eq_zero_of_forall_integral_compactPlotSmooth F G hsmooth ν
      ((continuous_of_mem_infinitePlotSmoothFunctions hsmooth b.property).mul
        (continuous_of_mem_infinitePlotSmoothFunctions hsmooth (act D f).property))
    intro τ
    let ψ : S₀ := ⟨⟨fun y => b.val y * τ.val.val y,
      mul_mem_infinitePlotSmoothFunctions b.property τ.val.property⟩, τ.property.mul_left⟩
    have hψ (y : H) (hy : ψ.val.val y ≠ 0) : y ∈ interior C₁ := by
      rw [← hb]
      exact fun he => hy (by change b.val y * τ.val.val y = 0; rw [he, zero_mul])
    have hψC : tsupport ψ.val.val ⊆ C₁ := closure_minimal
      (fun y hy => interior_subset (hψ y hy)) hC₁.isClosed
    have hTsC : tsupport (T ψ).val.val ⊆ C₁ := (hTs ψ).trans hψC
    have hC₁O : C₁ ⊆ O := hC₁₂.trans (interior_subset.trans hC₂O)
    have hprod := hProd (T ψ) (hTsC.trans hC₁O)
    have hFibre (r : Ω) : ∫ y, Φ r y * (T ψ).val.val y ∂ν = 0 := by
      let g : S := ⟨χ r, hχ r⟩
      calc (∫ y, Φ r y * (T ψ).val.val y ∂ν) = ∫ y, g.val y * (T ψ).val.val y ∂ν := by
            apply integral_congr_ae
            exact Eventually.of_forall fun y => by
              change Φ r y * (T ψ).val.val y = g.val y * (T ψ).val.val y
              by_cases hy : y ∈ C₁
              · change _ = (cutoff.val y * Φ r y) * (T ψ).val.val y
                rw [hOne y hy, one_mul]
              · rw [image_eq_zero_of_notMem_tsupport (fun hz => hy (hTsC hz)), mul_zero, mul_zero]
        _ = ∫ y, (act D g).val y * ψ.val.val y ∂ν := (hT g ψ).symm
        _ = 0 := by
          apply integral_eq_zero_of_ae
          exact Eventually.of_forall fun y => by
            change (act D g).val y * ψ.val.val y = 0
            by_cases hy : ψ.val.val y = 0
            · rw [hy, mul_zero]
            · have hnear := isOpen_interior.mem_nhds (hψ y hy)
              obtain ⟨h, hloc, hz⟩ := hFib r y (hC₁O (interior_subset (hψ y hy)))
              have hg : g.val =ᶠ[𝓝 y] h.val := by
                filter_upwards [hnear, hloc] with z hz hz'
                change cutoff.val z * Φ r z = h.val z
                rw [hOne z (interior_subset hz), one_mul, hz']
              rw [(plotSmoothEnvelopingAction_eventuallyEq hcalc D hg).eq_of_nhds,
                hz, zero_mul]
    calc (∫ y, b.val y * (act D f).val y * τ.val.val y ∂ν) =
        ∫ y, (act D f).val y * ψ.val.val y ∂ν := by
          congr 1
          funext y
          change _ = _ * (b.val y * τ.val.val y)
          ring
      _ = ∫ y, f.val y * (T ψ).val.val y ∂ν := hT f ψ
      _ = ∫ y, ∫ r, Φ r y * (T ψ).val.val y ∂measure ∂ν := by
        apply integral_congr_ae
        exact Eventually.of_forall fun y => by
          change f.val y * (T ψ).val.val y = ∫ r, Φ r y * (T ψ).val.val y ∂measure
          by_cases hy : y ∈ O
          · rw [hRep y hy, integral_mul_const]
          · have hz := image_eq_zero_of_notMem_tsupport (fun hz => hy (hC₁O (hTsC hz)))
            simp only [hz, mul_zero, integral_zero]
      _ = ∫ r, ∫ y, Φ r y * (T ψ).val.val y ∂ν ∂measure := integral_integral_swap hprod
      _ = 0 := by simp_rw [hFibre, integral_zero]
  have hz := congrFun hEq x
  change b.val x * (act D f).val x = 0 at hz
  rwa [hbx x (mem_singleton x), one_mul] at hz

end Langlands.Covering.CentralCover
