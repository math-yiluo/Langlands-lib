import Langlands.Analysis.OperatorTraceProof
import Langlands.Representation.RealReductive.InducedCartanCharacterReductionProof
import Langlands.Representation.RealReductive.ZeroGroupIdentityComponentCompactCentreProof

/-! # Translation of regular characters by central elements -/

noncomputable section

open MeasureTheory
open Langlands.Analysis.OperatorIdeals
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {χ : R.splitComponent →* ℂˣ}

/-- Left translation by an element of `⁰G` preserves the smooth test space for `χ`. -/
def leftTranslateTestFunction (hI : R.IsInnerType) (z : R.zeroGroup) :
    TestFunction R χ →ₗ[ℂ] TestFunction R χ where
  toFun f := by
    let := moduleNormedRing 𝔸
    let := moduleNormedAlgebra 𝔸
    let := R.expChartedSpace
    let := R.lieGroup ∞
    obtain ⟨hs, hc, he⟩ := (mem_testFunction R).mp f.property
    refine ⟨fun g => f.val ((z : G)⁻¹ * g), (mem_testFunction R).mpr ⟨?_, ?_, ?_⟩⟩
    · exact hs.comp (contMDiff_const.mul contMDiff_id)
    · exact hc.comp_homeomorph (Homeomorph.mulLeft z⁻¹)
    · intro a g
      rw [← mul_assoc, ← R.splitComponent_commute hI a (z : G)⁻¹, mul_assoc, he]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem leftTranslateTestFunction_apply (hI : R.IsInnerType) (z : R.zeroGroup)
    (f : TestFunction R χ) (g : G) :
    (R.leftTranslateTestFunction hI z f).val g = f.val ((z : G)⁻¹ * g) := rfl

variable {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {π : HilbertRepresentation.{v, w} G}
    {Θ : R.zeroGroup → ℂ}

/-- If `π(z)` acts by `c` and left translation by `z` preserves regularity, the regular
character takes the value `c * Θ(g)` at `z * g`. -/
theorem regularCharacterFunction_mul_of_scalar
    (hI : R.IsInnerType) (hχ : Continuous χ) (hΘ : IsRegularCharacterFunction π χ μ Θ)
    (z : R.zeroGroup) (c : ℂ) (hz : ∀ x : π.Space, π.action (z : G) x = c • x)
    (hreg : ∀ g : R.zeroGroup, R.IsRegular (g : G) → R.IsRegular ((z * g : R.zeroGroup) : G))
    (g : R.zeroGroup) (hg : R.IsRegular (g : G)) : Θ (z * g) = c * Θ g := by
  have ht (f : TestFunction R χ) :
      (∫ x : R.zeroGroup, f.val (x : G) * Θ (z * x) ∂μ) =
        ∫ x : R.zeroGroup, f.val (x : G) * (c * Θ x) ∂μ := by
    let fz := R.leftTranslateTestFunction hI z f
    obtain ⟨T, hT, htr, hInt⟩ := hΘ.2.2 _ f.property
    obtain ⟨Tz, _, htrz, hIz⟩ := hΘ.2.2 _ fz.property
    have hTz : Tz = c • T := by
      ext x
      rw [(hIz x).2, smul_apply, (hInt x).2, ← integral_smul,
        ← integral_mul_left_eq_self (μ := μ) (fun y : R.zeroGroup =>
          fz.val (y : G) • π.action (y : G) x) z]
      apply integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [fz, leftTranslateTestFunction_apply, Subgroup.coe_mul, inv_mul_cancel_left,
        map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, hz, smul_comm c]
    calc
      _ = ∫ x : R.zeroGroup, fz.val (x : G) * Θ x ∂μ := by
        simpa only [fz, leftTranslateTestFunction_apply, Subgroup.coe_mul, inv_mul_cancel_left] using
          integral_mul_left_eq_self (μ := μ) (fun x : R.zeroGroup => fz.val (x : G) * Θ x) z
      _ = operatorTrace Tz := htrz.symm
      _ = c * operatorTrace T := by rw [hTz, operatorTrace_smul c T hT]
      _ = _ := by
        rw [htr, ← integral_const_mul]
        simp only [mul_left_comm c]
  have hχ' : Continuous (fun a : R.splitComponent => (χ a : ℂ)) :=
    Units.continuous_val.comp hχ
  have hloc := locallyIntegrable_of_integrable_testFunction hI χ hχ' μ hΘ.2.1
  have hloc_z : LocallyIntegrable (fun x => Θ (z * x)) μ := by
    change LocallyIntegrable (Θ ∘ Homeomorph.mulLeft z) μ
    apply (locallyIntegrable_map_homeomorph (Homeomorph.mulLeft z)).mp
    change LocallyIntegrable Θ (Measure.map (fun x => z * x) μ)
    rwa [(measurePreserving_mul_left μ z).map_eq]
  let S := R.zeroReductive hI
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := S.expChartedSpace
  let : T2Space G := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  let := R.secondCountableTopology_zeroGroup
  have := S.isManifold ∞
  have hae : (fun x => Θ (z * x)) =ᵐ[μ] fun x => c * Θ x := by
    apply ae_eq_of_integral_contMDiff_smul_eq 𝓘(ℝ, S.lieAlgebra) hloc_z (hloc.smul c)
    intro b hb hbc
    have hφ := ofReal_mem_testFunction_zeroReductive hI hb hbc
    let f := R.extendTestFunction hI χ (fun x => (b x : ℂ))
    have hf := R.extendTestFunction_mem_testFunction hI χ hχ' hφ
    have he (x : R.zeroGroup) : f (x : G) = (b x : ℂ) :=
      congrFun (R.extendTestFunction_restrict hI χ _) x
    simpa only [he, Complex.real_smul, Pi.smul_apply, smul_eq_mul] using ht ⟨f, hf⟩
  have hopen : IsOpen {x : R.zeroGroup | R.IsRegular (x : G)} :=
    R.isOpen_regularSet.preimage continuous_subtype_val
  exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hae) hopen
    (hΘ.1.comp (continuous_const.mul continuous_id).continuousOn (fun x hx => hreg x hx))
    (continuousOn_const.mul hΘ.1) hg

/-- The value of a regular character at a central translate is multiplied by the scalar
  through which the central element acts on the representation. -/
theorem regularCharacterFunction_mul_of_mem_center
    (hI : R.IsInnerType) (hχ : Continuous χ) (hΘ : IsRegularCharacterFunction π χ μ Θ)
    (z : R.zeroGroup) (hz : (z : G) ∈ Subgroup.center G) (c : ℂ)
    (hπ : ∀ x : π.Space, π.action (z : G) x = c • x)
    (g : R.zeroGroup) (hg : R.IsRegular (g : G)) : Θ (z * g) = c * Θ g := by
  refine R.regularCharacterFunction_mul_of_scalar hI hχ hΘ z c hπ ?_ g hg
  intro x hx
  have hadj : R.adjoint (z : G) = 1 := LinearEquiv.ext (R.adjoint_eq_self_of_mem_center hz)
  have he : R.adjoint (((z * x : R.zeroGroup) : G)) = R.adjoint (x : G) := by
    rw [Subgroup.coe_mul, map_mul, hadj, one_mul]
  simpa only [IsRegular, weylDiscriminant, weylDiscriminantCoefficients, he] using hx

end Langlands.RealReductive.RealReductiveGroup
