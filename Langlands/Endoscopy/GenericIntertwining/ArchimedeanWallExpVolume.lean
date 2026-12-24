import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallVolume
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Exponential Haar measure on the radical in a prescribed basis -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall

open Langlands.RealReductive Langlands.LinearLieGroup Function Filter
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped _root_.Topology
open private nilradicalLeviConjEquiv tendsto_nilradicalLeviConj_regular
  exists_nilradicalExpChartDensity from Langlands.Representation.RealReductive.ParabolicNilradicalLangHaar

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  (P : ParabolicPair R) {d : ℕ} (b : Module.Basis (Fin d) ℝ P.nilradical)

private def contraction (i : ℕ) : P.leviSubgroup :=
  let a : P.leviSubgroup :=
    ⟨R.exp P.regularLie, P.splitSubgroup_le_leviSubgroup (P.exp_mem_splitSubgroup P.regular_mem)⟩
  (a ^ i)⁻¹

/-- Exponential coordinates in the given basis. -/
def expChart : (Fin d → ℝ) ≃ₜ P.nilradicalSubgroup :=
  b.equivFun.symm.toContinuousLinearEquiv.toHomeomorph.trans P.nilradicalExpHomeomorph

private def expLin (i : ℕ) : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ) :=
  ((b.equivFun.symm.trans (P.nilradicalLeviAd (contraction P i))).trans
    b.equivFun).toContinuousLinearEquiv

private theorem exp_equivariant (i : ℕ) : expChart P b ∘ expLin P b i =
    nilradicalLeviConjEquiv P (contraction P i) ∘ expChart P b := by
  funext x
  change P.nilradicalExpHomeomorph (b.equivFun.symm (b.equivFun
    (P.nilradicalLeviAd (contraction P i) (b.equivFun.symm x)))) = _
  rw [b.equivFun.symm_apply_apply, P.nilradicalExpHomeomorph_nilradicalLeviAd]
  rfl

/-- Conjugation by inverse powers of the regular split element contracts the chart. -/
def contractingExp : ContractingChart d P.nilradicalSubgroup where
  chart := expChart P b
  act i := nilradicalLeviConjEquiv P (contraction P i)
  lin := expLin P b
  equivariant := exp_equivariant P b
  contracts x := by
    rw [(expChart P b).isEmbedding.tendsto_nhds_iff]
    have hzero : expChart P b 0 = 1 := by
      change P.nilradicalExpHomeomorph (b.equivFun.symm 0) = 1
      rw [map_zero, P.nilradicalExpHomeomorph_zero]
    have he (i : ℕ) : expChart P b (expLin P b i x) =
        P.nilradicalLeviConj (contraction P i) (expChart P b x) :=
      congrFun (exp_equivariant P b i) x
    simp only [comp_def, he, hzero]
    exact tendsto_nilradicalLeviConj_regular P (expChart P b x)

variable [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]

/-- Use ordinary real coordinate volume in exponential coordinates. -/
def expVolume : Measure P.nilradicalSubgroup := volume.map (expChart P b)

theorem expVolume_haar : IsHaarMeasure (expVolume P b) := by
  let : LocallyCompactSpace P.nilradicalSubgroup :=
    P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let : SecondCountableTopology P.nilradicalSubgroup :=
    P.nilradicalExpHomeomorph.symm.secondCountableTopology
  let := R.t2Space
  obtain ⟨U, δ, ho, h0, hc, hn, hp, he⟩ := exists_nilradicalExpChartDensity P haar b
  exact (contractingExp P b).isHaarMeasure_map ho h0 hc hn hp he

theorem expVolume_change (b' : Module.Basis (Fin d) ℝ P.nilradical) :
    let f := b.equivFun.symm.trans b'.equivFun
    expVolume P b = ENNReal.ofReal |(LinearMap.det f.toLinearMap)⁻¹| • expVolume P b' := by
  let f := b.equivFun.symm.trans b'.equivFun
  have hf : LinearMap.det f.toLinearMap ≠ 0 := by
    rw [← LinearEquiv.coe_det]
    exact (LinearEquiv.det f).ne_zero
  have hm : Measurable f.toLinearMap := f.toLinearMap.continuous_of_finiteDimensional.measurable
  have he : (expChart P b : _ → _) = expChart P b' ∘ f.toLinearMap := by
    funext x
    change P.nilradicalExpHomeomorph (b.equivFun.symm x) =
      P.nilradicalExpHomeomorph (b'.equivFun.symm (b'.equivFun (b.equivFun.symm x)))
    rw [b'.equivFun.symm_apply_apply]
  change volume.map (expChart P b) = _ • volume.map (expChart P b')
  rw [he, ← Measure.map_map (expChart P b').measurable hm,
    Real.map_linearMap_volume_pi_eq_smul_volume_pi hf,
    Measure.map_smul _ (expChart P b').measurable.aemeasurable]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall
