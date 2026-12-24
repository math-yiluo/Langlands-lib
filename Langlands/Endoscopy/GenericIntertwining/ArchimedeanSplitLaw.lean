import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitConvergence
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanHalfModulus
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-! # Haar measure on the smooth split Weyl quotient -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.HarmonicAnalysis
  MeasureTheory QuotientIntegration RootFourier

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R} {F : Type*} [RCLike F]
  {ι : SL2.G F →ₜ* G} (p : SplitRadical ι P) {w : WeylLift P P}

private def identify (P : ParabolicPair R) : P.nilradicalSubgroup ≃ₜ radical P :=
  Homeomorph.setCongr (by rw [radical, P.coverN_id])

private def project (w : WeylLift P P) (n : P.nilradicalSubgroup) : w.domain :=
  Quotient.mk _ (identify P n)

private theorem project_coord (w : WeylLift P P) (x : F) :
    project w (p.coord x) = p.quotient w x :=
  congrArg (Quotient.mk _) (Subtype.ext (p.coe_coord x))

theorem right_quotient (w : WeylLift P P) (x y : F) :
    rightTranslate w.intersection (identify P (p.coord y)) (p.quotient w x) =
      p.quotient w (x + y) := by
  rw [← p.project_coord, ← p.project_coord, p.add]
  rfl

theorem quotient_injective (hw : ι sl2Weyl = w.rep) : Function.Injective (p.quotient w) := by
  intro x y h
  have ht := congrArg (rightTranslate w.intersection (identify P (p.coord (-y)))) h
  rw [p.right_quotient, p.right_quotient, add_neg_cancel, ← sub_eq_add_neg] at ht
  have he := congrArg w.height ht
  rw [p.quotient_height hw, p.quotient_height hw] at he
  have hH : p.H ≠ 0 := by
    obtain ⟨δ, _, hδ⟩ := p.normalized
    intro h0
    rw [h0, map_zero] at hδ
    norm_num at hδ
  by_contra hne
  have hh : 0 < Split.height (x - y) := Real.log_pos (by
    have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    exact lt_add_of_pos_right _ (by positivity))
  have hz : Split.height (0 : F) = 0 := by simp [Split.height]
  rw [hz, zero_div, zero_smul] at he
  exact (smul_ne_zero (half_pos hh).ne' hH) he

/-- The intersection defining the left quotient introduces no identifications. -/
def projection (hw : ι sl2Weyl = w.rep) : P.nilradicalSubgroup ≃ₜ w.domain := by
  have hq := (leftQuotient_isOpenQuotientMap w.intersection).comp
    (identify P).isOpenQuotientMap
  have hi : Function.Injective (project w) := by
    intro n m he
    obtain ⟨x, rfl⟩ := p.coord.surjective n
    obtain ⟨y, rfl⟩ := p.coord.surjective m
    rw [p.project_coord, p.project_coord] at he
    rw [p.quotient_injective hw he]
  exact (Equiv.ofBijective (project w) ⟨hi, hq.surjective⟩).toHomeomorphOfContinuousOpen
    hq.continuous hq.isOpenMap

theorem projection_coord (hw : ι sl2Weyl = w.rep) (x : F) :
    p.projection hw (p.coord x) = p.quotient w x := p.project_coord w x

variable [MeasurableSpace F] [BorelSpace F] (μ : AdditiveHaarMeasure F)
  [MeasurableSpace w.domain] [BorelSpace w.domain]

theorem measure_right (n : radical P) :
    MeasurePreserving (rightTranslate w.intersection n) (p.quotientMeasure μ w)
      (p.quotientMeasure μ w) := by
  obtain ⟨m, rfl⟩ := (identify P).surjective n
  obtain ⟨y, rfl⟩ := p.coord.surjective m
  have hm := (rightTranslate w.intersection (identify P (p.coord y))).measurable
  have hq := (p.continuous_quotient w).measurable
  refine ⟨hm, ?_⟩
  rw [quotientMeasure, Measure.map_map hm hq,
    show rightTranslate w.intersection (identify P (p.coord y)) ∘ p.quotient w =
      p.quotient w ∘ (· + y) from funext fun x => p.right_quotient w x y,
    ← Measure.map_map hq (measurable_add_const y), map_add_right_eq_self]

variable [MeasurableSpace G] [BorelSpace G]

theorem measure_conj (z : P.leviSubgroup) :
    (p.measure μ).map (P.nilradicalConj z) =
      ENNReal.ofReal (Real.exp (-(2 * P.rho (P.splitCoord z)))) • p.measure μ := by
  let := R.locallyCompactSpace
  let := R.secondCountableTopology
  let : LocallyCompactSpace P.nilradicalSubgroup :=
    P.isClosed_nilradicalSubgroup.locallyCompactSpace
  let : SecondCountableTopology P.nilradicalSubgroup :=
    TopologicalSpace.Subtype.secondCountableTopology (P.nilradicalSubgroup : Set G)
  let : TopologicalSpace.PseudoMetrizableSpace P.nilradicalSubgroup :=
    p.coord.symm.isEmbedding.pseudoMetrizableSpace
  let : T2Space P.nilradicalSubgroup := p.coord.symm.isEmbedding.t2Space
  let : Measure.Regular ((p.measure μ).map (P.nilradicalConj z)) :=
    Measure.Regular.map (P.nilradicalConj z).toHomeomorph
  let : Measure.Regular (ENNReal.ofReal (Real.exp (-(2 * P.rho (P.splitCoord z)))) •
      p.measure μ) := Measure.Regular.smul ENNReal.ofReal_ne_top
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro f
  have he : MeasurableEmbedding (P.nilradicalConj z) :=
    (P.nilradicalConj z).toHomeomorph.measurableEmbedding
  rw [he.integral_map,
    P.integral_nilradicalConj, modulus_splitCoord, integral_smul_measure,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.exp_neg]

theorem map_projection (hw : ι sl2Weyl = w.rep) :
    (p.measure μ).map (p.projection hw) = p.quotientMeasure μ w := by
  rw [measure, Measure.map_map (p.projection hw).measurable p.coord.measurable,
    show p.projection hw ∘ p.coord = p.quotient w from funext (p.projection_coord hw)]
  rfl

/-- The quotient Jacobian in the split chart with a Weyl lift reversing `ρ`. -/
theorem measureLaw (hw : ι sl2Weyl = w.rep) (hρ : ∀ X, P.rho (w.split X) = -P.rho X) :
    w.MeasureLaw (p.quotientMeasure μ w) where
  right := p.measure_right μ
  conj m X := by
    let m' : P.leviSubgroup := ⟨m, m.property.1⟩
    let z := m' * P.splitPartExp X
    let e := p.projection hw
    let φ := (e.symm.trans (P.nilradicalConj z).toHomeomorph).trans e
    have he (n : P.nilradicalSubgroup) : φ (e n) = e (P.nilradicalConj z n) := by
      change e (P.nilradicalConj z (e.symm (e n))) = _
      rw [e.symm_apply_apply]
    refine ⟨φ, φ.measurable, ?_, ?_⟩
    · intro u
      obtain ⟨n, rfl⟩ := (identify P).surjective u
      refine ⟨identify P (P.nilradicalConj z n), ?_, he n⟩
      change (z : G) * (n : G) * (z : G)⁻¹ = _
      rw [show (z : G) = (m : G) * P.coverA (MonoidHom.id G) X by
        rw [P.coverA_id, ← P.coe_splitPartExp]; rfl]
      rfl
    · have hz : P.splitCoord z = X := P.splitCoord_mul_splitPartExp (m := m') m.property X
      have hm : Measurable (P.nilradicalConj z) := (P.nilradicalConj z).continuous.measurable
      rw [← p.map_projection μ hw, Measure.map_map φ.measurable e.measurable,
        show φ ∘ e = e ∘ P.nilradicalConj z from funext he,
        ← Measure.map_map e.measurable hm,
        p.measure_conj, Measure.map_smul, hz, hρ,
        show -P.rho X - P.rho X = -(2 * P.rho X) by ring]
      exact e.measurable.aemeasurable

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.SplitRadical
