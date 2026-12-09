import Langlands.Representation.RealReductive.RegularCharacter
import Langlands.Representation.RealReductive.WeylDiscriminantPolynomial
import Langlands.Analysis.ManifoldTestDistribution
import Langlands.Analysis.OperatorTraceProof
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Group.Measure

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.LinearLieGroup
open scoped ContDiff Manifold Topology

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- The zero group of a group with trivial squared real characters is the whole group. -/
def fullSliceEquiv (h₀ : R.zeroGroup = ⊤) : R.zeroGroup ≃ₜ* G where
  toFun := Subtype.val
  invFun g := ⟨g, h₀.symm ▸ Subgroup.mem_top g⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val
  continuous_invFun := continuous_id.subtype_mk _

@[simp]
theorem fullSliceEquiv_apply (h₀ : R.zeroGroup = ⊤) (g : R.zeroGroup) :
    R.fullSliceEquiv h₀ g = (g : G) := rfl

@[simp]
theorem coe_fullSliceEquiv_symm (h₀ : R.zeroGroup = ⊤) (g : G) :
    ((R.fullSliceEquiv h₀).symm g : G) = g := rfl

/-- With full zero group and trivial split Lie component, the slice tests are the
smooth compactly supported functions on the group. -/
theorem mem_testFunction_of_fullSlice (h₀ : R.zeroGroup = ⊤)
    (hs : R.lieSplitComponent = ⊥) {χ : R.splitComponent →* ℂˣ} {f : G → ℂ} :
    f ∈ TestFunction R χ ↔
      (letI := moduleNormedRing 𝔸
       letI := moduleNormedAlgebra 𝔸
       letI := R.expChartedSpace
       ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f) ∧ HasCompactSupport f := by
  rw [mem_testFunction]
  refine and_congr_right (fun _ => ⟨fun h => ?_, fun h => ?_⟩)
  · exact h.1.comp_homeomorph (R.fullSliceEquiv h₀).toHomeomorph.symm
  · refine ⟨h.comp_homeomorph (R.fullSliceEquiv h₀).toHomeomorph, fun a g => ?_⟩
    obtain ⟨X, hX, he⟩ := R.mem_splitComponent.mp a.property
    have hX' : X = 0 := (Submodule.mem_bot ℝ).mp (hs ▸ hX)
    have ha : a = 1 := Subtype.ext (by simpa [hX'] using he.symm)
    simp [ha]

section Measure

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {μ : Measure R.zeroGroup} {π : HilbertRepresentation.{v, w} G}
  {χ : R.splitComponent →* ℂˣ} {Θ : R.zeroGroup → ℂ}
  (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)

include hs in
/-- A regular trace representative on the full slice is locally integrable. -/
theorem locallyIntegrable_fullSliceCharacter (hΘ : IsRegularCharacterFunction π χ μ Θ) :
    LocallyIntegrable (Θ ∘ (R.fullSliceEquiv h₀).symm) (μ.map (R.fullSliceEquiv h₀)) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  let := R.lieGroup ∞
  let : T2Space G := R.isEmbedding.t2Space
  let : SecondCountableTopology G :=
    (Units.isOpenEmbedding_val.isEmbedding.comp R.isEmbedding).secondCountableTopology
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  let e := R.fullSliceEquiv h₀
  apply locallyIntegrable_iff.mpr
  intro K hK
  obtain ⟨U, hU, hKU, hUcompact⟩ := exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨φ, hφ, _, hsupp, hval⟩ :=
    exists_contMDiff_support_eq_eq_one_iff 𝓘(ℝ, R.lieAlgebra) (n := ⊤) hU hK.isClosed hKU
  let f : G → ℂ := fun g => φ g
  have hφcompact : HasCompactSupport φ := by
    change IsCompact (closure (Function.support φ))
    rwa [hsupp]
  have hf : f ∈ TestFunction R χ := (R.mem_testFunction_of_fullSlice h₀ hs).mpr
    ⟨Complex.ofRealCLM.contDiff.contMDiff.comp hφ, hφcompact.comp_left Complex.ofReal_zero⟩
  have hi : Integrable (fun g : G => f g * Θ (e.symm g)) (μ.map e) := by
    apply e.toHomeomorph.measurableEmbedding.integrable_map_iff.mpr
    change Integrable (fun g : R.zeroGroup => f (e g) * Θ (e.symm (e g))) μ
    rw [show (fun g : R.zeroGroup => f (e g) * Θ (e.symm (e g))) =
        (fun g : R.zeroGroup => f (g : G) * Θ g) by
      funext g
      rw [e.symm_apply_apply]
      rfl]
    exact hΘ.2.1 f hf
  refine hi.integrableOn.congr_fun (fun g hg => ?_) hK.measurableSet
  simp [f, e, (hval g).mp hg]

variable [μ.IsHaarMeasure]

include hs in
/-- A scalar group element acts on a regular trace representative by that scalar.
Regularity must be preserved by left translation by the element. -/
theorem fullSliceCharacter_mul (hΘ : IsRegularCharacterFunction π χ μ Θ)
    (z : G) (c : ℂ) (hz : ∀ x : π.Space, π.action z x = c • x)
    (hreg : ∀ g, R.IsRegular g → R.IsRegular (z * g))
    (g : G) (hg : R.IsRegular g) :
    Θ ((R.fullSliceEquiv h₀).symm (z * g)) = c * Θ ((R.fullSliceEquiv h₀).symm g) := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := R.expChartedSpace
  let := R.lieGroup ∞
  let : T2Space G := R.isEmbedding.t2Space
  let : SecondCountableTopology G :=
    (Units.isOpenEmbedding_val.isEmbedding.comp R.isEmbedding).secondCountableTopology
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace R.lieAlgebra G
  let e := R.fullSliceEquiv h₀
  let m := μ.map e
  let : m.IsHaarMeasure := e.isHaarMeasure_map μ
  let D : G → ℂ := Θ ∘ e.symm
  have hD : LocallyIntegrable D m := R.locallyIntegrable_fullSliceCharacter h₀ hs hΘ
  have hTc (f : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G) :
      ∃ T : π.Space →L[ℂ] π.Space, IsTraceClass T ∧
        operatorTrace T = (∫ x, (f : G → ℂ) x * D x ∂m) ∧
        ∀ x : π.Space, T x = ∫ y, (f : G → ℂ) y • π.action y x ∂m := by
    have hf := (R.mem_testFunction_of_fullSlice h₀ hs (χ := χ)).mpr
      ⟨f.contMDiff, f.hasCompactSupport⟩
    obtain ⟨T, hT, ht, hI⟩ := hΘ.2.2 f hf
    refine ⟨T, hT, ht.trans ?_, fun x => (hI x).2.trans ?_⟩
    · have hmap := e.toHomeomorph.measurableEmbedding.integral_map (μ := μ)
        (fun g => (f : G → ℂ) g * D g)
      change (∫ g, (f : G → ℂ) g * D g ∂m) =
        ∫ g : R.zeroGroup, (f : G → ℂ) (e g) * Θ (e.symm (e g)) ∂μ at hmap
      simp only [e.symm_apply_apply] at hmap
      exact hmap.symm
    · exact (e.toHomeomorph.measurableEmbedding.integral_map (μ := μ)
        (fun g => (f : G → ℂ) g • π.action g x)).symm
  have htest (f : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G) :
      (∫ x, (f : G → ℂ) x * D (z * x) ∂m) = ∫ x, (f : G → ℂ) x * (c * D x) ∂m := by
    let fz : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G :=
      ⟨fun x => (f : G → ℂ) (z⁻¹ * x), f.contMDiff.comp (contMDiff_const.mul contMDiff_id),
        f.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft z⁻¹)⟩
    obtain ⟨T, hT, ht, hI⟩ := hTc f
    obtain ⟨Tz, _, htz, hIz⟩ := hTc fz
    have hTz : Tz = c • T := by
      ext x
      rw [hIz, smul_apply, hI, ← integral_smul,
        ← integral_mul_left_eq_self (fun y => (fz : G → ℂ) y • π.action y x) z]
      apply integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [fz, inv_mul_cancel_left, map_mul, mul_apply_eq_comp, hz, smul_comm c]
    calc
      _ = ∫ x, (fz : G → ℂ) x * D x ∂m := by
        simpa only [fz, inv_mul_cancel_left] using
          integral_mul_left_eq_self (μ := m) (fun x => (fz : G → ℂ) x * D x) z
      _ = operatorTrace Tz := htz.symm
      _ = c * operatorTrace T := by rw [hTz, operatorTrace_smul c T hT]
      _ = _ := by
        rw [ht, ← integral_const_mul]
        simp only [mul_left_comm c]
  have hleft : LocallyIntegrable (fun x => D (z * x)) m := by
    change LocallyIntegrable (D ∘ Homeomorph.mulLeft z) m
    apply (locallyIntegrable_map_homeomorph (Homeomorph.mulLeft z)).mp
    change LocallyIntegrable D (Measure.map (fun x => z * x) m)
    rwa [(measurePreserving_mul_left m z).map_eq]
  have hae : (fun x => D (z * x)) =ᵐ[m] fun x => c * D x := by
    apply ae_eq_of_integral_contMDiff_smul_eq 𝓘(ℝ, R.lieAlgebra) hleft (hD.smul c)
    intro f hf hcompact
    let fℂ : ManifoldTestFunction 𝓘(ℝ, R.lieAlgebra) G :=
      ⟨fun x => (f x : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp hf,
        hcompact.comp_left Complex.ofReal_zero⟩
    simpa only [fℂ, Complex.real_smul, Pi.smul_apply, smul_eq_mul] using htest fℂ
  have hc : ContinuousOn D R.regularSet :=
    hΘ.1.comp e.symm.continuous.continuousOn (fun x hx => hx)
  exact Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hae) R.isOpen_regularSet
    (hc.comp (continuous_const.mul continuous_id).continuousOn (fun x hx => hreg x hx))
    (continuousOn_const.mul hc) hg

end Measure

end Langlands.RealReductive.RealReductiveGroup
