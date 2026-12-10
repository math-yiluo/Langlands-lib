import Langlands.Representation.Archimedean.HarishChandraCharacterConjugation
import Langlands.Representation.RealReductive.DiscreteSeriesHilbertCoefficientsProof
import Langlands.Representation.RealReductive.FullSliceRegularCharacter

/-! # Conjugation of a regular character on a full zero group -/

noncomputable section

open Function MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Archimedean
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G) [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]

/-- On a full zero group with trivial split Lie component, the regular character of a
representation is invariant under any conjugation preserving regularity. -/
theorem fullSliceCharacter_conj (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    {π : HilbertRepresentation.{v, w} G} {χ : R.splitComponent →* ℂˣ}
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {Θ : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction π χ μ Θ) (a : G)
    (hreg : ∀ g, R.IsRegular g → R.IsRegular (a * g * a⁻¹)) {g : G} (hg : R.IsRegular g) :
    Θ ((R.fullSliceEquiv h₀).symm (a * g * a⁻¹)) = Θ ((R.fullSliceEquiv h₀).symm g) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  let := R.lieGroup ∞
  let := R.t2Space
  let := R.secondCountableTopology
  let := R.locallyCompactSpace
  let e := R.fullSliceEquiv h₀
  let m := μ.map e
  let : m.IsHaarMeasure := e.isHaarMeasure_map μ
  let : m.IsMulRightInvariant := R.isMulRightInvariant_of_isHaarMeasure m
  let D : G → ℂ := Θ ∘ e.symm
  let b := (Homeomorph.mulLeft a).trans (Homeomorph.mulRight a⁻¹)
  have hb (x : G) : b x = a * x * a⁻¹ := rfl
  have hμb : MeasurePreserving b m m :=
    (measurePreserving_mul_right m a⁻¹).comp (measurePreserving_mul_left m a)
  have hD : LocallyIntegrable D m := R.locallyIntegrable_fullSliceCharacter h₀ hs hΘ
  have hDb : LocallyIntegrable (D ∘ b) m := by
    apply (locallyIntegrable_map_homeomorph b).mp
    rwa [hμb.map_eq]
  have hT (f : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G) :
      ∃ T : π.Space →L[ℂ] π.Space, IsTraceClass T ∧
        operatorTrace T = (∫ x, (f : G → ℂ) x * D x ∂m) ∧
        ∀ x : π.Space, Integrable (fun y => (f : G → ℂ) y • π.action y x) m ∧
          T x = ∫ y, (f : G → ℂ) y • π.action y x ∂m := by
    have hf := (R.mem_testFunction_of_fullSlice h₀ hs (χ := χ)).mpr
      ⟨f.contMDiff, f.hasCompactSupport⟩
    obtain ⟨T, hTc, ht, hI⟩ := hΘ.2.2 f hf
    let ee := e.toHomeomorph.measurableEmbedding
    refine ⟨T, hTc, ht.trans ?_, fun x => ⟨?_, ?_⟩⟩
    · have h := ee.integral_map (μ := μ) (fun y : G => (f : G → ℂ) y * D y)
      change (∫ y, (f : G → ℂ) y * D y ∂m) =
        ∫ y : R.zeroGroup, (f : G → ℂ) (e y) * Θ (e.symm (e y)) ∂μ at h
      simp only [e.symm_apply_apply] at h
      exact h.symm
    · exact ee.integrable_map_iff.mpr (hI x).1
    · exact (hI x).2.trans
        (ee.integral_map (μ := μ) (fun y : G => (f : G → ℂ) y • π.action y x)).symm
  have htest (f : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G) :
      (∫ x, (f : G → ℂ) x * D (b x) ∂m) = ∫ x, (f : G → ℂ) x * D x ∂m := by
    let fa := conjugateManifoldTest 𝓘(ℝ, R.lieAlgebra) a⁻¹ f
    have hfa (x : G) : (fa : G → ℂ) (b x) = (f : G → ℂ) x := by
      simp [fa, hb, mul_assoc]
    obtain ⟨T, hTc, ht, hI⟩ := hT f
    obtain ⟨Ta, _, hta, hIa⟩ := hT fa
    have hTa : Ta = ((π.action a).comp T).comp (π.action a⁻¹) := by
      ext1 x
      let F : G → π.Space := fun y => (f : G → ℂ) y • π.action y (π.action a⁻¹ x)
      calc
        Ta x = ∫ y, (fa : G → ℂ) y • π.action y x ∂m := (hIa x).2
        _ = ∫ y, (fa : G → ℂ) (b y) • π.action (b y) x ∂m :=
          (hμb.integral_comp b.measurableEmbedding (fun y => (fa : G → ℂ) y • π.action y x)).symm
        _ = ∫ y, π.action a (F y) ∂m := by
          apply integral_congr_ae (ae_of_all _ fun y => ?_)
          rw [hfa, hb, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp]
          simp only [F, map_smul]
        _ = π.action a (∫ y, F y ∂m) := (π.action a).integral_comp_comm (hI _).1
        _ = _ := congrArg (π.action a) (hI _).2.symm
    have hInv : (π.action a⁻¹).comp (π.action a) = ContinuousLinearMap.id ℂ π.Space := by
      change π.action a⁻¹ * π.action a = 1
      rw [← map_mul, inv_mul_cancel, map_one]
    calc
      _ = ∫ x, (fa : G → ℂ) x * D x ∂m := by
        simpa only [hfa] using hμb.integral_comp b.measurableEmbedding
          (fun y => (fa : G → ℂ) y * D y)
      _ = operatorTrace Ta := hta.symm
      _ = operatorTrace T := by
        rw [hTa, (operatorTraceCyclicity _ _ T (π.action a) (π.action a⁻¹) hTc).2.2, hInv,
          ContinuousLinearMap.comp_id]
      _ = _ := ht
  have hae : (D ∘ b) =ᵐ[m] D := by
    apply ae_eq_of_integral_contMDiff_smul_eq 𝓘(ℝ, R.lieAlgebra) hDb hD
    intro f hf hcompact
    let fℂ : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G :=
      ⟨fun x => (f x : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp hf,
        hcompact.comp_left Complex.ofReal_zero⟩
    simpa only [fℂ, Complex.real_smul, Pi.smul_apply, smul_eq_mul, comp_apply] using htest fℂ
  have hc : ContinuousOn D R.regularSet :=
    hΘ.1.comp e.symm.continuous.continuousOn (fun x hx => hx)
  have hcb : ContinuousOn (D ∘ b) R.regularSet :=
    hc.comp b.continuous.continuousOn (fun x hx => hreg x hx)
  exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hae) R.isOpen_regularSet hcb hc hg

end Langlands.RealReductive.RealReductiveGroup
