import Langlands.BaseChange.KappaParabolicConstantTerm
import Langlands.BaseChange.TwistedOrbitalFibreIntegration
import Langlands.BaseChange.TwistedVanDijk.KernelFunction

/-! # Compact conjugation of determinant-weighted constant terms -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory GeneralLinear HarmonicAnalysis ParabolicConstantTerm TwistedVanDijk

universe u

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (κ : Fˣ →* Circle) (hκ : Continuous κ)

attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  unipotentSubgroup_secondCountable unipotentSubgroup_locallyCompact
  integralGL_compactSpace integralGL_secondCountable

variable [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]

/-- The determinant weight compensates for conjugation by a member of the averaging compact. -/
theorem kappaCompactAverage_mul_conj
    (μK : Measure (standardMaximalCompact F n)) [μK.IsHaarMeasure]
    (f : SchwartzBruhat (GeneralLinear n F)) (a : standardMaximalCompact F n)
    (g : GeneralLinear n F) :
    ((κ (determinant (a : GeneralLinear n F)) : Circle) : ℂ) *
      kappaCompactAverage F κ hκ μK f ((a : GeneralLinear n F)⁻¹ * g * a) =
        kappaCompactAverage F κ hκ μK f g := by
  rw [kappaCompactAverage_apply, kappaCompactAverage_apply, ← integral_const_mul]
  rw [← integral_mul_left_eq_self (μ := μK)
    (fun k : standardMaximalCompact F n =>
      ((κ (determinant (k : GeneralLinear n F)) : Circle) : ℂ) *
        f ((k : GeneralLinear n F)⁻¹ * g * k)) a]
  apply integral_congr_ae
  filter_upwards [] with k
  simp only [Subgroup.coe_mul, map_mul, Circle.coe_mul, mul_inv_rev, mul_assoc]

variable (B : BlockShape n)

/-- Evaluation as a normalized integral of the compact average over the ambient radical. -/
theorem kappaParabolicConstantTerm_apply_average
    (f : SchwartzBruhat (GeneralLinear n F)) (m : B.Levi F) :
    kappaParabolicConstantTerm F B κ hκ f m =
      ((LocalFieldData.ofInstances F).leviHalfModulus B m : ℂ) *
        ∫ u : B.unipotentSubgroup F,
          kappaCompactAverage F κ hκ (standardCompactHaar F n) f
            (B.leviEmbedding F m * (u : GeneralLinear n F))
          ∂orbitalDescentRadicalHaar (E := F) B := by
  rw [kappaParabolicConstantTerm_apply_unipotentSubgroup B κ hκ
    (orbitalDescentRadicalHaar (E := F) B) (orbitalDescentRadicalHaar_integral B)
    (standardCompactHaar F n)]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with u
  rw [kappaCompactAverage_apply]
  apply integral_congr_ae
  filter_upwards [] with k
  rw [mul_comm (f _)]
  simp only [mul_assoc]

/-- The normalized weighted constant term has determinant covariance under the integral Levi. -/
def KappaCompactConstantTermCovarianceStatement : Prop :=
  ∀ (f : SchwartzBruhat (GeneralLinear n F)) (m a : B.Levi F),
    B.leviEmbedding F a ∈ integralGL F n →
      ((κ (determinant (B.leviEmbedding F a)) : Circle) : ℂ) *
        kappaParabolicConstantTerm F B κ hκ f (a⁻¹ * m * a) =
          kappaParabolicConstantTerm F B κ hκ f m

set_option maxHeartbeats 800000 in
theorem kappaCompactConstantTermCovariance :
    KappaCompactConstantTermCovarianceStatement F κ hκ B := by
  intro f m a ha
  let k : standardMaximalCompact F n := ⟨B.leviEmbedding F a, ha⟩
  let fK := kappaCompactAverage F κ hκ (standardCompactHaar F n) f
  let μ := orbitalDescentRadicalHaar (E := F) B
  let e := unipotentConj B a
  let φ : B.unipotentSubgroup F → ℂ :=
    fun u => fK (B.leviEmbedding F m * (u : GeneralLinear n F))
  have hφ : Continuous φ := fK.continuous.comp (continuous_const.mul continuous_subtype_val)
  have he : ∫ u, φ (e u) ∂μ = ∫ u, φ u ∂μ := by
    calc
      _ = ∫ u, φ u ∂μ.map e :=
        (integral_map e.continuous.measurable.aemeasurable hφ.aestronglyMeasurable).symm
      _ = _ := by rw [map_unipotentConj_eq B μ ha]
  have hδ : (LocalFieldData.ofInstances F).leviHalfModulus B (a⁻¹ * m * a) =
      (LocalFieldData.ofInstances F).leviHalfModulus B m := by
    simp only [map_mul, map_inv]
    rw [mul_right_comm, inv_mul_cancel, one_mul]
  rw [kappaParabolicConstantTerm_apply_average F κ hκ B,
    kappaParabolicConstantTerm_apply_average F κ hκ B, hδ, mul_left_comm, ← integral_const_mul]
  congr 1
  change (∫ u : B.unipotentSubgroup F, ((κ (determinant (k : GeneralLinear n F)) : Circle) : ℂ) *
    fK (B.leviEmbedding F (a⁻¹ * m * a) * (u : GeneralLinear n F)) ∂μ) = ∫ u, φ u ∂μ
  rw [← he]
  apply integral_congr_ae
  filter_upwards [] with u
  have hprod :
      B.leviEmbedding F (a⁻¹ * m * a) * (u : GeneralLinear n F) =
        (k : GeneralLinear n F)⁻¹ *
          (B.leviEmbedding F m * (e u : GeneralLinear n F)) * k := by
    change B.leviEmbedding F (a⁻¹ * m * a) * (u : GeneralLinear n F) =
      (B.leviEmbedding F a)⁻¹ *
        (B.leviEmbedding F m * (unipotentConj B a u : GeneralLinear n F)) * B.leviEmbedding F a
    simp only [map_mul, map_inv, coe_unipotentConj]
    group
  rw [hprod]
  exact kappaCompactAverage_mul_conj F κ hκ (standardCompactHaar F n) f k _

end Langlands.BaseChange
