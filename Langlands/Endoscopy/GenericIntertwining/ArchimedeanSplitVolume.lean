import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitLinear
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitScale
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # Computing the quotient scale from the pinned root vectors -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.LinearLieGroup
  Langlands.HarmonicAnalysis Langlands.LocalFactor.Archimedean _root_.MeasureTheory Module
open scoped NNReal Pointwise

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P S : ParabolicPair R} {Q : ParabolicPair P.zeroLevi} {w : WeylLift Q Q}
  (B : RootBases S) (b : WeylLift S (P.refinement Q)) {r : ℝ≥0}

private local instance (w : WeylLift Q Q) : MeasurableSpace w.ambient.reverseSpace := borel _
private local instance (w : WeylLift Q Q) : BorelSpace w.ambient.reverseSpace := ⟨rfl⟩

section Field

variable {F : Type*} [RCLike F] {ι : SL2.G F →ₜ* P.zeroLeviSubgroup} (p : SplitRadical ι Q)
  (hQ : Q.IsMinimal) (hw : ι sl2Weyl = w.rep) {n : ℕ} (hn : finrank ℝ F = n)

/-- Coordinates of the target inversion basis in the field of the split chart. -/
def basisParam : Fin n → F :=
  let e := p.integrationCoord hQ hw
  e.symm ∘ B.inversionBasis b w.ambient ∘ finCongr (e.finrank_eq.symm.trans hn).symm

include hQ hw hn

theorem exp_basisParam (i : Fin n) :
    (ι (sl2Upper (p.basisParam B b hQ hw hn i)) : G) =
      (w.ambient.reverseExpHomeomorph (B.inversionBasis b w.ambient
        (finCongr ((p.integrationCoord hQ hw).finrank_eq.symm.trans hn).symm i))).val := by
  rw [← p.exp_integrationCoord hQ hw]
  simp only [basisParam, Function.comp_apply, LinearEquiv.apply_symm_apply]

variable [MeasurableSpace w.domain] [BorelSpace w.domain] [MeasurableSpace w.ambient.domain]
  [BorelSpace w.ambient.domain] [MeasurableSpace F] [BorelSpace F]

set_option maxHeartbeats 900000 in
theorem quotientScale_volume (μ : AdditiveHaarMeasure F) (hr : r ≠ 0) :
    (w.ambient.quotientScale (w.ambientMeasure (p.quotientMeasure μ w))
      (B.rootVolume r b w.ambient) : ℝ) =
    μ.measure.real (parallelepiped (p.basisParam B b hQ hw hn)) / (r : ℝ) ^ n := by
  let e := p.integrationCoord hQ hw
  let A := B.inversionBasis b w.ambient
  let ν := r ^ finrank ℝ w.ambient.reverseSpace • A.addHaar
  have : Measure.IsAddHaarMeasure ν := Measure.IsAddHaarMeasure.nnreal_smul _ (pow_ne_zero _ hr)
  let V := w.ambient.expDomain '' parallelepiped A
  have hd : finrank ℝ w.ambient.reverseSpace = n := e.finrank_eq.symm.trans hn
  have hV : (B.rootVolume r b w.ambient).real V = (r : ℝ) ^ n := by
    change ((ν.map w.ambient.expDomain) V).toReal = _
    rw [w.ambient.expDomain.measurableEmbedding.map_apply, Set.preimage_image_eq _
      w.ambient.expDomain.injective]
    simp only [ν, Measure.smul_apply, A.addHaar_self, smul_eq_mul, ENNReal.smul_def,
      mul_one, ENNReal.coe_toReal, NNReal.coe_pow, hd]
  have hu : (w.ambientMeasure (p.quotientMeasure μ w)).real V =
      μ.measure.real (parallelepiped (p.basisParam B b hQ hw hn)) := by
    have hm : MeasurableEmbedding e := e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    have he : e ⁻¹' (parallelepiped A) = parallelepiped (p.basisParam B b hQ hw hn) := by
      change e ⁻¹' (parallelepiped A) = parallelepiped ((e.symm ∘ A) ∘ finCongr hd.symm)
      rw [parallelepiped_comp_equiv]
      change _ = parallelepiped (e.symm.toLinearMap ∘ A)
      rw [← image_parallelepiped]
      exact (e.toEquiv.image_symm_eq_preimage _).symm
    rw [p.ambientMeasure_eq_map hQ hw]
    change (((μ.measure.map e).map w.ambient.expDomain) V).toReal = _
    rw [w.ambient.expDomain.measurableEmbedding.map_apply, Set.preimage_image_eq _
      w.ambient.expDomain.injective, hm.map_apply, he]
    rfl
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  have := p.finite_quotientMeasure μ hw
  have := w.finite_ambientMeasure (p.quotientMeasure μ w)
  have : IsFiniteMeasureOnCompacts (B.rootVolume r b w.ambient) := w.ambient.finite_map_expDomain ν
  rw [w.ambient.quotientScale_eq _ (B.rootVolume r b w.ambient)
    (w.measureLaw_ambientMeasure _ (p.law μ hw)) (p.ambient_nonzero μ w)
    (w.ambient.measureLaw_expDomain ν) (w.ambient.map_expDomain_ne_zero ν)
    (V := V) (by rw [hV]; exact pow_ne_zero _ (NNReal.coe_ne_zero.mpr hr)), hu, hV]

end Field

variable [MeasurableSpace w.domain] [BorelSpace w.domain] [MeasurableSpace w.ambient.domain]
  [BorelSpace w.ambient.domain]

theorem real_scale {ι : SL2.G ℝ →ₜ* P.zeroLeviSubgroup} (p : SplitRadical ι Q)
    (hQ : Q.IsMinimal) (hw : ι sl2Weyl = w.rep) (c : ℝ≥0) (hc : 0 < c) (hr : r ≠ 0) :
    (w.ambient.quotientScale (w.ambientMeasure (p.quotientMeasure (realScaledMeasure c hc) w))
      (B.rootVolume r b w.ambient) : ℝ) =
    c * |p.basisParam B b hQ hw (finrank_self ℝ) 0| / (r : ℝ) := by
  rw [p.quotientScale_volume B b hQ hw (finrank_self ℝ) _ hr,
    realScaledMeasure_measure, measureReal_nnreal_smul_apply, parallelepiped_eq_sum_segment,
    Finset.univ_unique, Finset.sum_singleton, Fin.default_eq_zero, segment_eq_uIcc,
    Real.volume_real_interval, sub_zero, pow_one]

private theorem complex_area (z : Fin 2 → ℂ) :
    volume.real (parallelepiped z) = |(z 0).re * (z 1).im - (z 1).re * (z 0).im| := by
  rw [← Complex.orthonormalBasisOneI.addHaar_eq_volume, measureReal_def,
    Measure.addHaar_parallelepiped, ENNReal.toReal_ofReal (abs_nonneg _),
    Complex.toBasis_orthonormalBasisOneI, Basis.det_apply, Matrix.det_fin_two]
  simp only [Basis.toMatrix_apply, Complex.coe_basisOneI_repr, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]

theorem complex_scale {ι : SL2.G ℂ →ₜ* P.zeroLeviSubgroup} (p : SplitRadical ι Q)
    (hQ : Q.IsMinimal) (hw : ι sl2Weyl = w.rep) (c : ℝ≥0) (hc : 0 < c) (hr : r ≠ 0) :
    let z := p.basisParam B b hQ hw Complex.finrank_real_complex
    (w.ambient.quotientScale (w.ambientMeasure (p.quotientMeasure (complexScaledMeasure c hc) w))
      (B.rootVolume r b w.ambient) : ℝ) =
    c * 2 * |(z 0).re * (z 1).im - (z 1).re * (z 0).im| / (r : ℝ) ^ 2 := by
  dsimp only
  rw [p.quotientScale_volume B b hQ hw Complex.finrank_real_complex _ hr,
    complexScaledMeasure_measure, measureReal_nnreal_smul_apply, NNReal.coe_mul,
    NNReal.coe_ofNat, complex_area]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical
