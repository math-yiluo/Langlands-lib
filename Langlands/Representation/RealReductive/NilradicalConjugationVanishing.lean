import Langlands.Representation.RealReductive.CentrallyFiniteFunctionConstantTermProof
import Langlands.Representation.RealReductive.ParabolicNilradicalLangInjective

/-! # Vanishing along conjugation by the nilradical -/

set_option autoImplicit false
noncomputable section

open MeasureTheory UniversalEnvelopingAlgebra Langlands.LinearLieGroup
open scoped ContDiff Manifold TensorProduct Langlands.RealReductive

namespace Langlands.RealReductive

open RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

open private centralOrbitMap from Langlands.Representation.RealReductive.CoefficientCentralAnnihilator

private theorem finite_of_cofinite_annihilator {V : Type w} [AddCommGroup V] [Module ℂ V]
    (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (x : V)
    (h : FiniteDimensional ℂ (R.envelopingCenter ⧸ centralAnnihilator d x)) :
    IsEnvelopingCenterFinite R d x := by
  let T := centralOrbitMap d x
  have he : (centralAnnihilator d x).restrictScalars ℂ = LinearMap.ker T := by ext; rfl
  change FiniteDimensional ℂ (R.envelopingCenter ⧸ (centralAnnihilator d x).restrictScalars ℂ) at h
  rw [he] at h
  have hr : FiniteDimensional ℂ (LinearMap.range T) :=
    FiniteDimensional.of_surjective T.quotKerEquivRange.toLinearMap T.quotKerEquivRange.surjective
  rw [← Submodule.span_eq (LinearMap.range T), LinearMap.coe_range] at hr
  exact hr

/-- Central finiteness is stable under two-sided translation in an inner-type group. -/
theorem IsEnvelopingCenterFiniteFunction.translate {f : G → ℂ}
    (hf : IsEnvelopingCenterFiniteFunction R f) (hI : R.IsInnerType) (a b : G) :
    IsEnvelopingCenterFiniteFunction R (fun g => f (a * g * b)) := by
  obtain ⟨I,hfin,htrans⟩ := exists_commonCentralAnnihilator hI hf
  obtain ⟨V,d,x,hx,hs,hd,rfl⟩ := htrans a b
  exact ⟨V,d,x,hx,hs,hd,finite_of_cofinite_annihilator d x hfin⟩

namespace ParabolicPair

variable (P : ParabolicPair R)

local notation "N" => P.nilradicalSubgroup

variable [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup] (μN : Measure P.nilradicalSubgroup) [μN.IsHaarMeasure]

/-- The Lang substitution at the inverse, applied with the inverted Haar measure. -/
theorem integral_mul_levi_eq_lang_smul (z : P.leviSubgroup)
    (hinj : Function.Injective (P.nilradicalLangLinear z⁻¹)) (f : G → ℂ) :
    (∫ n : N, f ((n : G) * (z : G)) ∂μN) = P.nilradicalLangJacobian z⁻¹ •
      ∫ n : N, f ((n : G)⁻¹ * (z : G) * (n : G)) ∂μN := by
  let := R.t2Space
  let : SecondCountableTopology N := P.nilradicalExpHomeomorph.symm.secondCountableTopology
  let : LocallyCompactSpace N := P.nilradicalExpHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let := P.isMulRightInvariant_nilradical μN
  have : μN.inv.IsHaarMeasure := {}
  have he : MeasurableEmbedding (fun n : N => n⁻¹) := (MeasurableEquiv.inv N).measurableEmbedding
  have h := P.integral_nilradicalLangSubstitution_of_injective μN.inv z⁻¹ hinj
    (fun n => f ((n : G)⁻¹ * (z : G)))
  rw [Measure.inv_def, he.integral_map, he.integral_map] at h
  simp only [Subgroup.coe_inv, inv_inv, coe_nilradicalLangMap] at h
  refine h.trans (congrArg (fun c : ℂ => P.nilradicalLangJacobian z⁻¹ • c) ?_)
  exact integral_congr_ae (ae_of_all _ fun n => congrArg f (by group))

set_option maxHeartbeats 600000 in
/-- Vanishing of the nilradical conjugation integral of any two-sided zero-group translate. -/
theorem integral_nilradical_conjugation_eq_zero (hXi : ConstantTermXiEstimateStatement.{u,v})
    (hI : R.IsInnerType) {d : R.IwasawaCoordinates} {f : G → ℂ}
    (hf : IsEnvelopingCenterFiniteFunction R f) (hb : RapidXiDecay d (fun g : R.zeroGroup => f g))
    (H : P.splitZeroPart) (hH : H ≠ 0) (m : P.leviGroup.zeroGroup) (Y : P.splitZeroPart)
    (z : P.leviSubgroup) (hz : z = (m : P.leviSubgroup) * P.splitPartExp Y)
    (hinj : Function.Injective (P.nilradicalLangLinear z⁻¹)) (a b : R.zeroGroup) :
    ∫ n : N, f ((a : G) * ((n : G)⁻¹ * (z : G) * (n : G)) * (b : G)) ∂μN = 0 := by
  let k (g : G) := f ((a : G) * g * (b : G))
  have hk : RapidXiDecay d (fun g : R.zeroGroup => k g) := by
    intro r _
    obtain ⟨B,hB,h⟩ := hb.compact_bound hI r (isCompact_singleton (x := (a : G)))
      (isCompact_singleton (x := (b : G)))
    exact ⟨B,hB,fun g => h g (a * g * b) (Set.mem_singleton _) (Set.mem_singleton _) rfl⟩
  have h0 : (∫ n : N, k ((n : G) * (z : G)) ∂μN) = 0 := by
    have he (n : N) : (n : G) * (z : G) = (P.nilradicalTranslate m Y n : G) := by
      rw [hz, Subgroup.coe_mul, ← mul_assoc]
      rfl
    simp_rw [he]
    exact (P.centrallyFiniteFunctionConstantTerm hXi hI d μN k (hf.translate hI a b) hk H hH m Y).2
  rw [P.integral_mul_levi_eq_lang_smul μN z hinj] at h0
  have hd : 0 < P.nilradicalLangJacobian z⁻¹ := by
    rw [nilradicalLangJacobian, abs_pos, ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_ne_iff]
    exact LinearMap.ker_eq_bot.mpr hinj
  exact (smul_eq_zero.mp h0).resolve_left hd.ne'

end ParabolicPair

end Langlands.RealReductive
