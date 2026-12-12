import Langlands.Covering.GenuineArchimedeanSeries
import Langlands.Geometry.Manifold.SmoothLocalParametricIntegral

/-! # Archimedean differentiation of adelic integrals -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w

namespace Langlands.Covering.GenuineAutomorphic

open Filter Set Langlands.Global Langlands.Geometry.Manifold _root_.Topology
open ArchimedeanGL (EnvelopingAlgebra SmoothFunctions envelopingAction envelopingGenerator
  complexify realLieAlgebraToMatrix)
open scoped Classical Manifold ContDiff Topology Matrix.Norms.Operator

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* AdelicGL K r}

local notation "G∞" => ArchimedeanGL K r
local notation "𝓘∞" => 𝓘(ℝ, ArchimedeanMatrix K r)
local notation "coords" => archimedeanGLCoordinates K r

private local instance : LocallyCompactSpace G∞ := by
  have : ProperSpace (ArchimedeanMatrix K r) := FiniteDimensional.proper ℝ _
  have : LocallyCompactSpace (ArchimedeanMatrix K r) := inferInstance
  have : LocallyCompactSpace (ArchimedeanMatrix K r)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  exact Units.isClosedEmbedding_embedProduct.locallyCompactSpace

private def realGenerator (X : GroupLieAlgebra 𝓘∞ G∞) : EnvelopingAlgebra K r :=
  envelopingGenerator K r (complexify K r ((realLieAlgebraToMatrix K r).symm X))

omit [IsTopologicalGroup E] in
private theorem envelopingDerivative_one (hp : IsOpenMap p) {φ : E → ℂ}
    (hf : IsArchimedeanSmooth p φ) : envelopingDerivative p 1 φ = φ := by
  funext e
  obtain ⟨h, hh⟩ := hf e
  rw [envelopingDerivative_eq_of_slice hp 1 hh, ArchimedeanGL.envelopingAction_one]
  have heq := (mem_of_mem_nhds hh) (1 : InfiniteAdelicGL K r) (by rw [map_one, map_one])
  simpa only [mul_one] using heq.symm

private theorem exists_smooth_extension_near_one {U : Set G∞} (hU : IsOpen U) (h1 : 1 ∈ U)
    {f : G∞ → ℂ} (hf : ContMDiffOn 𝓘∞ 𝓘(ℝ, ℂ) ∞ f U) :
    ∃ h : SmoothFunctions K r, (fun x : G∞ => h.val ((coords).symm x)) =ᶠ[𝓝 1] f := by
  have : SecondCountableTopology (ArchimedeanMatrix K r) :=
    inferInstanceAs (SecondCountableTopology (Fin r → Fin r → NumberField.mixedEmbedding.mixedSpace K))
  have : SecondCountableTopology (ArchimedeanMatrix K r)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  have : SecondCountableTopology G∞ := Units.isEmbedding_embedProduct.secondCountableTopology
  obtain ⟨S, hS, hS₁, hSU⟩ := exists_compact_subset hU h1
  obtain ⟨T, hT, hT₁, hTS⟩ := exists_compact_subset isOpen_interior hS₁
  obtain ⟨c, hc, _, hcsupp, hc₁⟩ := exists_contMDiff_support_eq_eq_one_iff 𝓘∞
    (n := ⊤) isOpen_interior hT.isClosed hTS
  let g (x : G∞) : ℂ := (c x : ℂ) * f x
  have hgc : ContMDiff 𝓘∞ 𝓘(ℝ, ℂ) ∞ g := by
    intro x
    by_cases hx : x ∈ U
    · have hcomplex : ContMDiff 𝓘∞ 𝓘(ℝ, ℂ) ∞ (fun y => (c y : ℂ)) :=
        (Complex.ofRealCLM.contDiff.contMDiff).comp hc
      have hprod : ContMDiffAt 𝓘∞ 𝓘(ℝ, ℂ × ℂ) ∞ (fun y => ((c y : ℂ), f y)) x :=
        hcomplex.contMDiffAt.prodMk_space ((hf x hx).contMDiffAt (hU.mem_nhds hx))
      exact (contDiff_mul : ContDiff ℝ ∞ (fun y : ℂ × ℂ => y.1 * y.2)).contMDiff.contMDiffAt.comp x hprod
    · have hxS : x ∈ Sᶜ := fun hmem => hx (hSU hmem)
      have hzero : g =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hxS] with y hy
        have hno : y ∉ Function.support c := by rw [hcsupp]; exact fun hm => hy (interior_subset hm)
        simp [g, Function.notMem_support.mp hno]
      exact contMDiffAt_const.congr_of_eventuallyEq hzero
  let h : SmoothFunctions K r := ⟨fun x => g (coords x), by
    change ContMDiff 𝓘∞ 𝓘(ℝ, ℂ) ∞ (fun x : G∞ => g (coords ((coords).symm x)))
    simpa only [ContinuousMulEquiv.apply_symm_apply] using hgc⟩
  refine ⟨h, ?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp hT₁] with x hx
  change g (coords ((coords).symm x)) = f x
  rw [ContinuousMulEquiv.apply_symm_apply]
  simp [g, (hc₁ x).mp hx]

/-- Integrate a family of left translates at each evaluation point. -/
def integralLeftTranslations {Ω : Type w} [MeasurableSpace Ω]
    (a : Ω → E) (μ : MeasureTheory.Measure Ω) (φ : E → ℂ) : E → ℂ :=
  fun e => ∫ x, φ (a x * e) ∂μ

/-- Integrating weighted left translates preserves archimedean smoothness given
integrable bounds on their enveloping derivatives, uniform on compact sets. -/
theorem archimedeanSmooth_weightedIntegral_of_dominated_envelopingDerivatives
    {Ω : Type w} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (a : Ω → E) (weight : Ω → ℂ) (hp : IsLocalHomeomorph p) {φ : E → ℂ}
    (hφ : IsArchimedeanSmooth p φ)
    (hmeas : ∀ D (e : E), MeasureTheory.AEStronglyMeasurable
      (fun x => weight x * envelopingDerivative p D φ (a x * e)) μ)
    (hdom : ∀ D (C : Set E), IsCompact C → ∃ b : Ω → ℝ,
      MeasureTheory.Integrable b μ ∧ ∀ x e, e ∈ C →
        ‖weight x * envelopingDerivative p D φ (a x * e)‖ ≤ b x) :
    IsArchimedeanSmooth p (fun e => ∫ x, weight x * φ (a x * e) ∂μ) := by
  intro g
  obtain ⟨o, ho, hp'⟩ := hp (1 : E)
  let v (z : G∞) := AdelicGL.ofInfinite K r ((coords).symm z)
  let U := v ⁻¹' o.target
  let lift (z : G∞) := o.symm (v z)
  have hv : Continuous v := (AdelicGL.ofInfinite K r).continuous.comp (coords).symm.continuous
  have hv1 : v 1 = 1 := by
    change AdelicGL.ofInfinite K r ((coords).symm 1) = 1
    rw [show (coords).symm (1 : G∞) = 1 from map_one _]
    exact map_one (AdelicGL.ofInfinite K r)
  have hpo : p (1 : E) = o 1 := congrFun hp' 1
  have hone : (1 : AdelicGL K r) ∈ o.target := by rw [← map_one p, hpo]; exact o.map_source ho
  have hU : IsOpen U := o.open_target.preimage hv
  have h1 : (1 : G∞) ∈ U := by change v 1 ∈ o.target; rwa [hv1]
  have hLift : ContinuousOn lift U := o.continuousOn_symm.comp hv.continuousOn (fun _ hz => hz)
  have hpLift (z : G∞) (hz : z ∈ U) : p (lift z) = v z :=
    (congrFun hp' _).trans (o.right_inv hz)
  let F (D : EnvelopingAlgebra K r) (x : Ω) (z : G∞) :=
    weight x * envelopingDerivative p D φ (a x * g * lift z)
  have hlift (x : Ω) := archimedeanLift_tsum_smooth (fun _ : Unit => weight x • φ) hp.isOpenMap
    (fun _ => hφ.smul (weight x)) (fun D C hC => by
      obtain ⟨b, _, hbound⟩ := hdom D _ (hC.image (continuous_const.mul continuous_id :
        Continuous (fun y : E => (a x)⁻¹ * y)))
      refine ⟨fun _ => b x, Summable.of_finite, fun _ y hy => ?_⟩
      rw [envelopingDerivative_smul hp.isOpenMap D (weight x) hφ]
      simpa only [Pi.smul_apply, smul_eq_mul, mul_inv_cancel_left] using
        hbound x ((a x)⁻¹ * y) ⟨y, hy, rfl⟩)
    hU hLift hpLift (a x * g)
  have hsum (D : EnvelopingAlgebra K r) (x : Ω) (z : G∞) :
      (∑' _ : Unit, envelopingDerivative p D (weight x • φ) (a x * g * lift z)) = F D x z := by
    simp only [F, tsum_fintype, Finset.univ_unique, Finset.sum_singleton,
      envelopingDerivative_smul hp.isOpenMap D (weight x) hφ, Pi.smul_apply, smul_eq_mul]
  have hs (D : EnvelopingAlgebra K r) (x : Ω) :
      ContMDiffOn 𝓘∞ 𝓘(ℝ, ℂ) ∞ (F D x) U := by
    simpa only [hsum] using (hlift x).1 D
  have hder (D : EnvelopingAlgebra K r) (x : Ω) (X : GroupLieAlgebra 𝓘∞ G∞)
      (z : G∞) (hz : z ∈ U) :
      groupDirectionalValue 𝓘∞ X (F D x) z = F (realGenerator X * D) x z := by
    simpa only [hsum] using! (hlift x).2 D X hz
  have hmeas' (D : EnvelopingAlgebra K r) (z : G∞) :
      MeasureTheory.AEStronglyMeasurable (fun x => F D x z) μ := by
    simpa only [F, mul_assoc] using hmeas D (g * lift z)
  have hdom' (D : EnvelopingAlgebra K r) (z : G∞) (hz : z ∈ U) :
      ∃ V ∈ 𝓝 z, ∃ b : Ω → ℝ, MeasureTheory.Integrable b μ ∧
        ∀ x y, y ∈ V → ‖F D x y‖ ≤ b x := by
    obtain ⟨C, hC, hzC, hCU⟩ := exists_compact_subset hU hz
    obtain ⟨b, hb, hbound⟩ := hdom D _ (hC.image_of_continuousOn
      ((continuousOn_const.mul hLift).mono hCU : ContinuousOn (fun y => g * lift y) C))
    refine ⟨C, mem_interior_iff_mem_nhds.mp hzC, b, hb, fun x y hy => ?_⟩
    simpa only [F, mul_assoc] using hbound x (g * lift y) ⟨y, hy, rfl⟩
  have hloc := contMDiffOn_integral_of_dominated_invariantDerivatives hU F
    (fun X D => realGenerator X * D) hs hder (fun D z _ => hmeas' D z) hdom' 1
  have hloc' : ContMDiffOn 𝓘∞ 𝓘(ℝ, ℂ) ∞ (fun z => ∫ x, weight x * φ (a x * (g * lift z)) ∂μ) U := by
    simpa only [F, envelopingDerivative_one hp.isOpenMap hφ, mul_assoc] using hloc
  obtain ⟨h, hh⟩ := exists_smooth_extension_near_one hU h1 hloc'
  refine ⟨h, ?_⟩
  let t (y : E) := coords (AdelicGL.infinite K r (p y))
  have ht : Continuous t := (coords).continuous.comp ((AdelicGL.infinite K r).continuous.comp hp.continuous)
  have ht₁ : t 1 = 1 := by simp [t, map_one]
  filter_upwards [o.open_source.mem_nhds ho, hh.comp_tendsto (ht₁ ▸ ht.tendsto 1)]
    with y hy hhy z hz
  have htz : t y = coords z := by
    rw [show t y = coords (AdelicGL.infinite K r (p y)) from rfl, hz, AdelicGL.infinite_ofInfinite]
  have hly : lift (t y) = y := by
    change o.symm (AdelicGL.ofInfinite K r ((coords).symm (t y))) = y
    rw [htz, ContinuousMulEquiv.symm_apply_apply, ← hz, show p y = o y from congrFun hp' y]
    exact o.left_inv hy
  change h.val ((coords).symm (t y)) = ∫ x, weight x * φ (a x * (g * lift (t y))) ∂μ at hhy
  rw [hly, htz, ContinuousMulEquiv.symm_apply_apply] at hhy
  exact hhy.symm

/-- Integrating left translates preserves archimedean smoothness given integrable
bounds on their enveloping derivatives, uniform on compact sets. -/
theorem archimedeanSmooth_integral_of_dominated_envelopingDerivatives
    {Ω : Type w} [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    (a : Ω → E) (hp : IsLocalHomeomorph p) {φ : E → ℂ}
    (hφ : IsArchimedeanSmooth p φ)
    (hmeas : ∀ D (e : E), MeasureTheory.AEStronglyMeasurable
      (fun x => envelopingDerivative p D φ (a x * e)) μ)
    (hdom : ∀ D (C : Set E), IsCompact C → ∃ b : Ω → ℝ,
      MeasureTheory.Integrable b μ ∧ ∀ x e, e ∈ C →
        ‖envelopingDerivative p D φ (a x * e)‖ ≤ b x) :
    IsArchimedeanSmooth p (integralLeftTranslations a μ φ) := by
  change IsArchimedeanSmooth p (fun e => ∫ x, φ (a x * e) ∂μ)
  simpa only [one_mul] using
    archimedeanSmooth_weightedIntegral_of_dominated_envelopingDerivatives (μ := μ) a (fun _ => 1) hp hφ
      (by simpa only [one_mul] using hmeas) (by simpa only [one_mul] using hdom)

end Langlands.Covering.GenuineAutomorphic
