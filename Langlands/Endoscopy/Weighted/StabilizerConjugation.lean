import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.Endoscopy.ActionOrbital
import Mathlib.MeasureTheory.Group.Integral

/-! # Orbital integrals of a group action at conjugate points

For a topological group `G` acting on a set `L`, conjugation by `x⁻¹` identifies the stabilizer
of `a` with the stabilizer of `x⁻¹ • a`, and left translation by `x⁻¹` identifies the two orbit
quotients. Transporting the measures along these identifications preserves compatibility and
orbital integrals. With Haar uniqueness this shows that the product of the mass of the
topologically unipotent part of the stabilizer with the orbital integral does not depend on the
point of the orbit nor on the compatible measures.
-/

noncomputable section

namespace Langlands.Endoscopy.Weighted.StabilizerConjugation

open MeasureTheory MeasureTheory.Measure MulAction Filter Topology
open Langlands.QuotientIntegration
open scoped NNReal ENNReal

universe u v

variable {G : Type u} [Group G] {L : Type v} [MulAction G L]

theorem mem_stabilizer_conj_iff (a : L) (x h : G) :
    x⁻¹ * h * x ∈ stabilizer G (x⁻¹ • a) ↔ h ∈ stabilizer G a := by
  rw [mem_stabilizer_iff, mem_stabilizer_iff, smul_smul,
    show x⁻¹ * h * x * x⁻¹ = x⁻¹ * h by group, ← smul_smul, smul_left_cancel_iff]

variable [TopologicalSpace G] [IsTopologicalGroup G] (a : L) (x : G)

/-- Conjugation by `x⁻¹` identifies the stabilizers of `a` and of `x⁻¹ • a`. -/
def stabilizerConj : stabilizer G a ≃ₜ* stabilizer G (x⁻¹ • a) :=
  let e : G ≃ₜ* G :=
    { toMulEquiv := MulAut.conj x⁻¹
      continuous_toFun := IsTopologicalGroup.continuous_conj _
      continuous_invFun := by
        change Continuous (fun h : G => x⁻¹⁻¹ * h * x⁻¹)
        rw [inv_inv]
        exact IsTopologicalGroup.continuous_conj x }
  subgroupContinuousMulEquiv e (stabilizer G a) (stabilizer G (x⁻¹ • a)) (fun h => by
    simpa [e] using mem_stabilizer_conj_iff a x h)

@[simp] theorem stabilizerConj_apply_coe (h : stabilizer G a) :
    (↑(stabilizerConj a x h) : G) = x⁻¹ * h.val * x := by
  change x⁻¹ * h.val * x⁻¹⁻¹ = x⁻¹ * h.val * x
  rw [inv_inv]

/-- Left translation by `x⁻¹` identifies the two orbit quotients. -/
def orbitQuotientConj : LeftQuotient (stabilizer G a) ≃ₜ
    LeftQuotient (stabilizer G (x⁻¹ • a)) :=
  Homeomorph.Quotient.congr (Homeomorph.mulLeft x⁻¹) (by
    intro c d
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    change d * c⁻¹ ∈ stabilizer G a ↔ (x⁻¹ * d) * (x⁻¹ * c)⁻¹ ∈ stabilizer G (x⁻¹ • a)
    rw [show (x⁻¹ * d) * (x⁻¹ * c)⁻¹ = x⁻¹ * (d * c⁻¹) * x by group]
    exact (mem_stabilizer_conj_iff a x (d * c⁻¹)).symm)

@[simp] theorem orbitQuotientConj_mk (c : G) :
    orbitQuotientConj a x (Quotient.mk _ c) = Quotient.mk _ (x⁻¹ * c) := rfl

theorem orbitFunction_conj (f : L → ℂ) (q : LeftQuotient (stabilizer G a)) :
    ActionOrbital.orbitFunction G (x⁻¹ • a) f (orbitQuotientConj a x q) =
      ActionOrbital.orbitFunction G a f q := by
  induction q using Quotient.inductionOn with
  | h c =>
    change f ((x⁻¹ * c)⁻¹ • x⁻¹ • a) = f (c⁻¹ • a)
    rw [smul_smul, show (x⁻¹ * c)⁻¹ * x⁻¹ = c⁻¹ by group]

/-- The positive part of a stabilizer is carried to the positive part by conjugation. -/
theorem stabilizerConj_preimage_positive (p : ℕ) :
    stabilizerConj a x ⁻¹' {t : stabilizer G (x⁻¹ • a) |
        Tendsto (fun n : ℕ => t ^ (p ^ n)) atTop (𝓝 1)} =
      {t : stabilizer G a | Tendsto (fun n : ℕ => t ^ (p ^ n)) atTop (𝓝 1)} := by
  ext t
  change Tendsto (fun n : ℕ => (stabilizerConj a x t) ^ (p ^ n)) atTop (𝓝 1) ↔
    Tendsto (fun n : ℕ => t ^ (p ^ n)) atTop (𝓝 1)
  constructor
  · intro h
    have h2 : Tendsto (fun n : ℕ => (stabilizerConj a x).symm ((stabilizerConj a x t) ^ (p ^ n)))
        atTop (𝓝 ((stabilizerConj a x).symm 1)) :=
      ((stabilizerConj a x).symm.continuous.tendsto 1).comp h
    rw [map_one] at h2
    refine h2.congr (fun n => ?_)
    rw [← map_pow, ContinuousMulEquiv.symm_apply_apply]
  · intro h
    have h2 : Tendsto (fun n : ℕ => stabilizerConj a x (t ^ (p ^ n)))
        atTop (𝓝 (stabilizerConj a x 1)) :=
      ((stabilizerConj a x).continuous.tendsto 1).comp h
    rw [map_one] at h2
    refine h2.congr (fun n => ?_)
    rw [map_pow]

section Compatible

variable [MeasurableSpace G] [BorelSpace G]
variable [MeasurableSpace (stabilizer G a)] [BorelSpace (stabilizer G a)]
variable [MeasurableSpace (stabilizer G (x⁻¹ • a))] [BorelSpace (stabilizer G (x⁻¹ • a))]
variable [MeasurableSpace (LeftQuotient (stabilizer G a))]
  [BorelSpace (LeftQuotient (stabilizer G a))]
variable [MeasurableSpace (LeftQuotient (stabilizer G (x⁻¹ • a)))]
  [BorelSpace (LeftQuotient (stabilizer G (x⁻¹ • a)))]
variable (μH : Measure (stabilizer G a)) [IsMulRightInvariant μH]
variable (μK : Measure (stabilizer G (x⁻¹ • a))) [IsMulRightInvariant μK]

omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (LeftQuotient (stabilizer G a))]
  [BorelSpace (LeftQuotient (stabilizer G a))]
  [MeasurableSpace (LeftQuotient (stabilizer G (x⁻¹ • a)))]
  [BorelSpace (LeftQuotient (stabilizer G (x⁻¹ • a)))] in
theorem quotientAverage_conj (hμK : μK = Measure.map (stabilizerConj a x) μH)
    (f : G → ℂ) (q : LeftQuotient (stabilizer G a)) :
    quotientAverage (stabilizer G (x⁻¹ • a)) μK f (orbitQuotientConj a x q) =
      quotientAverage (stabilizer G a) μH (fun c => f (x⁻¹ * c)) q := by
  induction q using Quotient.inductionOn with
  | h c =>
    rw [orbitQuotientConj_mk, quotientAverage_mk, quotientAverage_mk, hμK]
    calc
      (∫ h, f (h.val * (x⁻¹ * c)) ∂Measure.map (stabilizerConj a x) μH) =
          ∫ h, f (↑(stabilizerConj a x h) * (x⁻¹ * c)) ∂μH :=
        integral_map_equiv (stabilizerConj a x).toHomeomorph.toMeasurableEquiv _
      _ = _ := by
        simp only [stabilizerConj_apply_coe, mul_assoc, mul_inv_cancel_left]

/-- Left translation in the ambient group gives the Weil formula for the transported stabilizer
and orbit quotient measures. -/
theorem isCompatible_map_conj (μ : Measure G) [IsMulLeftInvariant μ]
    (hμK : μK = Measure.map (stabilizerConj a x) μH)
    (ν : Measure (LeftQuotient (stabilizer G a)))
    (hν : IsCompatible (stabilizer G a) μ μH ν) :
    IsCompatible (stabilizer G (x⁻¹ • a)) μ μK (Measure.map (orbitQuotientConj a x) ν) where
  nonzero := (Measure.map_ne_zero_iff
    (orbitQuotientConj a x).continuous.measurable.aemeasurable).2 hν.nonzero
  regular := by
    let := hν.regular
    exact Measure.Regular.map (orbitQuotientConj a x)
  right_invariant g := by
    let e := orbitQuotientConj a x
    let source := rightTranslate (stabilizer G a) g
    let target := rightTranslate (stabilizer G (x⁻¹ • a)) g
    refine ⟨target.continuous.measurable, ?_⟩
    have hcomm : target ∘ e = e ∘ source := by
      funext q
      induction q using Quotient.inductionOn with
      | h c =>
        simp only [e, source, target, Function.comp_apply, rightTranslate_mk,
          orbitQuotientConj_mk, mul_assoc]
    change Measure.map target (Measure.map e ν) = Measure.map e ν
    rw [Measure.map_map target.continuous.measurable e.continuous.measurable,
      hcomm, ← Measure.map_map e.continuous.measurable source.continuous.measurable]
    exact congrArg (Measure.map e) (hν.right_invariant g).map_eq
  averaging_integrable f hf hfc := by
    apply (integrable_map_equiv (orbitQuotientConj a x).toMeasurableEquiv _).2
    change Integrable (fun q => quotientAverage _ μK f (orbitQuotientConj a x q)) ν
    simp_rw [quotientAverage_conj a x μH μK hμK]
    exact hν.averaging_integrable (fun c => f (x⁻¹ * c))
      (hf.comp (Homeomorph.mulLeft x⁻¹).continuous)
      (hfc.comp_isClosedEmbedding (Homeomorph.mulLeft x⁻¹).isClosedEmbedding)
  integral_formula f hf hfc := by
    let e := orbitQuotientConj a x
    calc
      (∫ q, quotientAverage _ μK f q ∂Measure.map e ν) =
          ∫ q, quotientAverage _ μK f (e q) ∂ν := integral_map_equiv e.toMeasurableEquiv _
      _ = ∫ q, quotientAverage _ μH (fun c => f (x⁻¹ * c)) q ∂ν := by
        simp_rw [e, quotientAverage_conj a x μH μK hμK]
      _ = ∫ c, f (x⁻¹ * c) ∂μ :=
        hν.integral_formula (fun c => f (x⁻¹ * c))
          (hf.comp (Homeomorph.mulLeft x⁻¹).continuous)
          (hfc.comp_isClosedEmbedding (Homeomorph.mulLeft x⁻¹).isClosedEmbedding)
      _ = ∫ c, f c ∂μ := integral_mul_left_eq_self f x⁻¹

end Compatible

section Orbital

variable [MeasurableSpace (LeftQuotient (stabilizer G a))]
  [BorelSpace (LeftQuotient (stabilizer G a))]
variable [MeasurableSpace (LeftQuotient (stabilizer G (x⁻¹ • a)))]
  [BorelSpace (LeftQuotient (stabilizer G (x⁻¹ • a)))]

/-- Transport of the quotient measure by left translation preserves orbital integrals. -/
theorem orbitalIntegral_map_conj (ν : Measure (LeftQuotient (stabilizer G a))) (f : L → ℂ) :
    ActionOrbital.orbitalIntegral G (x⁻¹ • a) (Measure.map (orbitQuotientConj a x) ν) f =
      ActionOrbital.orbitalIntegral G a ν f := by
  let e := (orbitQuotientConj a x).toMeasurableEquiv
  have hfun : ActionOrbital.orbitFunction G (x⁻¹ • a) f ∘ e =
      ActionOrbital.orbitFunction G a f := funext (orbitFunction_conj a x f)
  change (∫ q, ActionOrbital.orbitFunction G (x⁻¹ • a) f q ∂Measure.map e ν) = _
  exact (integral_map_equiv e _).trans (congrArg (fun g => ∫ q, g q ∂ν) hfun)

end Orbital

section Positive

variable [MeasurableSpace G] [BorelSpace G]
variable [MeasurableSpace (stabilizer G a)] [BorelSpace (stabilizer G a)]
variable [MeasurableSpace (stabilizer G (x⁻¹ • a))] [BorelSpace (stabilizer G (x⁻¹ • a))]
variable [MeasurableSpace (LeftQuotient (stabilizer G a))]
  [BorelSpace (LeftQuotient (stabilizer G a))]
variable [MeasurableSpace (LeftQuotient (stabilizer G (x⁻¹ • a)))]
  [BorelSpace (LeftQuotient (stabilizer G (x⁻¹ • a)))]

omit [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (LeftQuotient (stabilizer G a))]
  [BorelSpace (LeftQuotient (stabilizer G a))]
  [MeasurableSpace (LeftQuotient (stabilizer G (x⁻¹ • a)))]
  [BorelSpace (LeftQuotient (stabilizer G (x⁻¹ • a)))] in
/-- The transport of a right-invariant measure along `stabilizerConj` is right invariant. -/
theorem isMulRightInvariant_map_conj (μH : Measure (stabilizer G a)) [IsMulRightInvariant μH] :
    IsMulRightInvariant (Measure.map (stabilizerConj a x) μH) := by
  refine ⟨fun g => ?_⟩
  have he : Measurable (stabilizerConj a x) := (stabilizerConj a x).continuous.measurable
  rw [Measure.map_map (measurable_mul_const g) he]
  have hcomm : (fun h => h * g) ∘ (stabilizerConj a x) =
      (stabilizerConj a x) ∘ (fun h => h * (stabilizerConj a x).symm g) := by
    funext h
    simp only [Function.comp_apply, map_mul, ContinuousMulEquiv.apply_symm_apply]
  rw [hcomm, ← Measure.map_map he (measurable_mul_const _), map_mul_right_eq_self]

/-- **Independence of the point.** For compatible measures at `a` and at `x⁻¹ • a` (for one left
Haar measure on `G`), the product of the mass of the topologically `p`-unipotent part of the
stabilizer with the orbital integral is the same at both points. -/
theorem positive_orbital_conj [LocallyCompactSpace G] [SecondCountableTopology G]
    (hHx : IsClosed (stabilizer G (x⁻¹ • a) : Set G))
    (μ : Measure G) [IsMulLeftInvariant μ] (p : ℕ)
    (dt : Measure (stabilizer G a)) [IsMulRightInvariant dt] [IsFiniteMeasureOnCompacts dt]
    [dt.IsOpenPosMeasure]
    (dt' : Measure (stabilizer G (x⁻¹ • a))) [IsMulRightInvariant dt']
    [IsFiniteMeasureOnCompacts dt'] [dt'.IsOpenPosMeasure]
    (ν : Measure (LeftQuotient (stabilizer G a)))
    (ν' : Measure (LeftQuotient (stabilizer G (x⁻¹ • a))))
    (hν : IsCompatible (stabilizer G a) μ dt ν)
    (hν' : IsCompatible (stabilizer G (x⁻¹ • a)) μ dt' ν') (f : L → ℂ) :
    ((dt' {t | Tendsto (fun n : ℕ => t ^ (p ^ n)) atTop (𝓝 1)}).toNNReal : ℂ) *
        ActionOrbital.orbitalIntegral G (x⁻¹ • a) ν' f =
      ((dt {t | Tendsto (fun n : ℕ => t ^ (p ^ n)) atTop (𝓝 1)}).toNNReal : ℂ) *
        ActionOrbital.orbitalIntegral G a ν f := by
  have : LocallyCompactSpace (stabilizer G (x⁻¹ • a)) := hHx.locallyCompactSpace
  have : SecondCountableTopology (stabilizer G (x⁻¹ • a)) :=
    TopologicalSpace.Subtype.secondCountableTopology (stabilizer G (x⁻¹ • a) : Set G)
  let dtm := Measure.map (stabilizerConj a x) dt
  have : IsMulRightInvariant dtm := isMulRightInvariant_map_conj a x dt
  have : IsFiniteMeasureOnCompacts dtm :=
    IsFiniteMeasureOnCompacts.map dt (stabilizerConj a x).toHomeomorph
  have : dtm.IsOpenPosMeasure :=
    (stabilizerConj a x).continuous.isOpenPosMeasure_map (stabilizerConj a x).surjective
  obtain ⟨c, -, hc⟩ := exists_eq_smul_of_isMulRightInvariant dtm dt'
  have h₁ := isCompatible_map_conj a x dt dtm μ rfl ν hν
  have hs := IsCompatible.smul_eq_smul hHx h₁ hν' (a := 1) (b := c) (one_smul _ _).symm hc
  rw [one_smul] at hs
  have hP : dtm {t | Tendsto (fun n : ℕ => t ^ (p ^ n)) atTop (𝓝 1)} =
      dt {t | Tendsto (fun n : ℕ => t ^ (p ^ n)) atTop (𝓝 1)} := by
    change Measure.map (stabilizerConj a x).toHomeomorph.toMeasurableEquiv dt _ = _
    rw [MeasurableEquiv.map_apply]
    exact congrArg dt (stabilizerConj_preimage_positive a x p)
  have hO : (c : ℂ) * ActionOrbital.orbitalIntegral G (x⁻¹ • a) ν' f =
      ActionOrbital.orbitalIntegral G a ν f := by
    rw [← orbitalIntegral_map_conj a x ν f, ← hs]
    unfold ActionOrbital.orbitalIntegral
    rw [integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul]
  rw [hc, Measure.smul_apply, hP, ENNReal.smul_def, smul_eq_mul, ENNReal.toNNReal_mul,
    ENNReal.toNNReal_coe, ← hO, NNReal.coe_mul, Complex.ofReal_mul]
  ring

end Positive

end Langlands.Endoscopy.Weighted.StabilizerConjugation
