import Langlands.Representation.RealReductive.NormOneRegularCharacterStatement
import Langlands.Representation.RealReductive.ZeroGroupHaar
import Langlands.Representation.RealReductive.ZeroGroupIdentityComponentCompactCentreProof
import Langlands.Representation.RealReductive.WeylDiscriminantPolynomial
import Langlands.Analysis.OperatorTraceProof
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # The trace identity determines the regular norm-one character -/

noncomputable section

open Filter MeasureTheory Set
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.LinearLieGroup
open scoped ContDiff Manifold Topology

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

private theorem splitElement_eq_one (hzero : R.zeroGroup = ⊤) (hR : R.IsInnerType)
    (a : R.splitComponent) : (a : G) = 1 := by
  obtain ⟨e, he⟩ := ((splitComponentProduct 𝔸 G R).2.2 hR).1.2
  let a₀ : R.zeroGroup := ⟨(a : G), hzero.symm ▸ Subgroup.mem_top (a : G)⟩
  have h : e (a₀, 1) = e (1, a) := by simp [he, a₀]
  have ha : (1 : R.splitComponent) = a := congrArg Prod.snd (e.injective h)
  exact (congrArg Subtype.val ha).symm

private theorem center_mul_isRegular (z : Subgroup.center G) (g : G) :
    R.IsRegular ((z : G) * g) ↔ R.IsRegular g := by
  have had : R.adjoint (z : G) = 1 :=
    LinearEquiv.ext fun X => R.adjoint_eq_self_of_mem_center z.property X
  simp only [RealReductiveGroup.IsRegular, RealReductiveGroup.weylDiscriminant,
    RealReductiveGroup.weylDiscriminantCoefficients, map_mul, had, one_mul]

variable [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

private theorem eqOn_of_normOne_test_integrals (hzero : R.zeroGroup = ⊤)
    (hR : R.IsInnerType) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (η : R.splitComponent →* ℂˣ) {a b : R.zeroGroup → ℂ}
    (ha : ContinuousOn a {g : R.zeroGroup | R.IsRegular (g : G)})
    (hb : ContinuousOn b {g : R.zeroGroup | R.IsRegular (g : G)})
    (h : ∀ f ∈ TestFunction R η,
      Integrable (fun g : R.zeroGroup => f (g : G) * a g) μ ∧
      Integrable (fun g : R.zeroGroup => f (g : G) * b g) μ ∧
      (∫ g : R.zeroGroup, f (g : G) * a g ∂μ) = ∫ g : R.zeroGroup, f (g : G) * b g ∂μ) :
    EqOn a b {g : R.zeroGroup | R.IsRegular (g : G)} := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  let := R.lieGroup ∞
  let := R.secondCountableTopology
  let := R.t2Space
  let := R.locallyCompactSpace
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let hall (g : G) : g ∈ R.zeroGroup := hzero.symm ▸ Subgroup.mem_top g
  let e : R.zeroGroup ≃ₜ* G :=
    { toMulEquiv :=
        { toFun := Subtype.val
          invFun := fun g => ⟨g, hall g⟩
          left_inv := fun _ => Subtype.ext rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
      continuous_toFun := continuous_subtype_val
      continuous_invFun := continuous_id.subtype_mk hall }
  let ν := μ.map e
  let : ν.IsHaarMeasure := e.isHaarMeasure_map μ
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  let A := a ∘ e.symm
  let B := b ∘ e.symm
  have hA : ContinuousOn A R.regularSet :=
    ha.comp e.symm.continuous.continuousOn (fun _ hg => hg)
  have hB : ContinuousOn B R.regularSet :=
    hb.comp e.symm.continuous.continuousOn (fun _ hg => hg)
  have hopen := R.isOpen_regularSet
  have hAE : ∀ᵐ g ∂ν, g ∈ R.regularSet → (A - B) g = 0 := by
    apply hopen.ae_eq_zero_of_integral_contMDiff_smul_eq_zero 𝓘(ℝ, R.lieAlgebra)
      ((hA.sub hB).locallyIntegrableOn hopen.measurableSet)
    intro φ hφs hφc _
    let f : G → ℂ := fun g => (φ g : ℂ)
    have hf : f ∈ TestFunction R η := by
      refine (mem_testFunction R).mpr
        ⟨Complex.ofRealCLM.contDiff.contMDiff.comp hφs,
          (hφc.comp_left Complex.ofReal_zero).comp_homeomorph e.toHomeomorph, ?_⟩
      intro a' g
      have ha' : a' = 1 := Subtype.ext (splitElement_eq_one hzero hR a')
      simp [ha']
    obtain ⟨hi, hj, heq⟩ := h f hf
    have hcomp (k : R.zeroGroup → ℂ) (g : R.zeroGroup) :
        f (e g) * k (e.symm (e g)) = f (g : G) * k g := by
      rw [e.symm_apply_apply]
      rfl
    have hi' : Integrable (fun g => f g * A g) ν :=
      he.integrable_map_iff.mpr (hi.congr (ae_of_all μ fun g => (hcomp a g).symm))
    have hj' : Integrable (fun g => f g * B g) ν :=
      he.integrable_map_iff.mpr (hj.congr (ae_of_all μ fun g => (hcomp b g).symm))
    have hdiff : (fun g : G => φ g • (A - B) g) =
        fun g => f g * A g - f g * B g := by
      funext g
      simp only [Pi.sub_apply, Complex.real_smul, f, mul_sub]
    rw [hdiff, integral_sub hi' hj', he.integral_map, he.integral_map]
    simp only [A, B, Function.comp_apply, hcomp, heq, sub_self]
  have heq : EqOn A B R.regularSet :=
    Measure.eqOn_open_of_ae_eq
      ((ae_restrict_iff' hopen.measurableSet).mpr
        (hAE.mono fun _ hg hreg => sub_eq_zero.mp (hg hreg)))
      hopen hA hB
  intro g hg
  simpa only [A, B, Function.comp_apply, e.symm_apply_apply] using heq (x := e g) hg

/-- Trace separation gives uniqueness, and translating the trace identity gives central
covariance on the regular part of a group equal to its norm-one subgroup. -/
theorem normOneRegularCharacter :
    NormOneRegularCharacterStatement.{u, v, w} R := by
  intro hzero hR μ hμ π η
  constructor
  · intro Θ Ψ hΘ hΨ
    apply eqOn_of_normOne_test_integrals hzero hR μ η hΘ.1 hΨ.1
    intro f hf
    obtain ⟨T, _, hT, hTf⟩ := hΘ.2.2 f hf
    obtain ⟨U, _, hU, hUf⟩ := hΨ.2.2 f hf
    have hTU : T = U := ContinuousLinearMap.ext fun x => (hTf x).2.trans (hUf x).2.symm
    exact ⟨hΘ.2.1 f hf, hΨ.2.1 f hf, hT.symm.trans (hTU ▸ hU)⟩
  · intro Θ hΘ z c hz
    let z₀ : R.zeroGroup := ⟨(z : G), hzero.symm ▸ Subgroup.mem_top (z : G)⟩
    let a (g : R.zeroGroup) := Θ (z₀ * g)
    let b (g : R.zeroGroup) := c * Θ g
    have ha : ContinuousOn a {g : R.zeroGroup | R.IsRegular (g : G)} :=
      hΘ.1.comp (continuous_const.mul continuous_id).continuousOn
        (fun g hg => (center_mul_isRegular (R := R) z (g : G)).mpr hg)
    have hb : ContinuousOn b {g : R.zeroGroup | R.IsRegular (g : G)} :=
      continuousOn_const.mul hΘ.1
    apply eqOn_of_normOne_test_integrals hzero hR μ η ha hb
    intro f hf
    let := moduleNormedRing 𝔸
    let := moduleNormedAlgebra 𝔸
    let := R.expChartedSpace
    let := R.lieGroup ∞
    let fz (g : G) := f ((z : G)⁻¹ * g)
    have hfz : fz ∈ TestFunction R η := by
      obtain ⟨hs, hc, _⟩ := (mem_testFunction R).mp hf
      refine (mem_testFunction R).mpr
        ⟨hs.comp contMDiff_mul_left,
          hc.comp_homeomorph (Homeomorph.mulLeft z₀⁻¹), ?_⟩
      intro a' g
      have ha' : a' = 1 := Subtype.ext (splitElement_eq_one hzero hR a')
      simp [ha']
    have htranslate (g : R.zeroGroup) : fz ((z₀ * g : R.zeroGroup) : G) = f (g : G) := by
      simp [fz, z₀]
    have h₁ := measurePreserving_mul_left μ z₀
    have hi : Integrable (fun g : R.zeroGroup => f (g : G) * a g) μ :=
      (h₁.integrable_comp_of_integrable (hΘ.2.1 fz hfz)).congr
        (ae_of_all μ fun g => by
          change fz (↑(z₀ * g)) * Θ (z₀ * g) = f (g : G) * Θ (z₀ * g)
          rw [htranslate])
    have hmul (g : R.zeroGroup) : f (g : G) * b g = c * (f (g : G) * Θ g) := by
      exact mul_left_comm _ _ _
    have hj : Integrable (fun g : R.zeroGroup => f (g : G) * b g) μ :=
      ((hΘ.2.1 f hf).const_mul c).congr (ae_of_all μ fun g => (hmul g).symm)
    refine ⟨hi, hj, ?_⟩
    obtain ⟨T, hTclass, hTtrace, hTf⟩ := hΘ.2.2 f hf
    obtain ⟨U, _, hUtrace, hUf⟩ := hΘ.2.2 fz hfz
    have hU : U = c • T := by
      ext x
      change U x = c • T x
      calc
        U x = ∫ g : R.zeroGroup, fz (g : G) • π.action (g : G) x ∂μ := (hUf x).2
        _ = ∫ g : R.zeroGroup, fz (↑(z₀ * g)) • π.action (↑(z₀ * g)) x ∂μ :=
          (integral_mul_left_eq_self (fun g : R.zeroGroup => fz (g : G) • π.action (g : G) x) z₀).symm
        _ = ∫ g : R.zeroGroup, c • (f (g : G) • π.action (g : G) x) ∂μ := by
          congr 1
          funext g
          rw [htranslate, Subgroup.coe_mul, map_mul, mul_apply_eq_comp, hz, smul_comm]
        _ = c • T x := by rw [integral_smul, ← (hTf x).2]
    calc
      (∫ g : R.zeroGroup, f (g : G) * a g ∂μ) =
          ∫ g : R.zeroGroup, fz (g : G) * Θ g ∂μ := by
        simpa only [a, htranslate] using
          integral_mul_left_eq_self (fun g : R.zeroGroup => fz (g : G) * Θ g) z₀
      _ = operatorTrace U := hUtrace.symm
      _ = c * operatorTrace T := by rw [hU, operatorTrace_smul c T hTclass]
      _ = ∫ g : R.zeroGroup, f (g : G) * b g ∂μ := by
        simp only [hmul, integral_const_mul, hTtrace]

end Langlands.RealReductive
