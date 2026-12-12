import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Analysis.Local.QuotientMass
import Langlands.BaseChange.Unitary.SimilitudeScalarTestPushforwardStatement
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Haar pushforward of compactly supported tests
-/

noncomputable section

namespace Langlands.QuotientIntegration

open Function MeasureTheory MeasureTheory.Measure CompactlySupportedContinuousMap
open scoped CompactlySupported

variable {A B : Type*} [CommGroup A] [CommGroup B]
  [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A] [IsTopologicalGroup B]

/-- An open surjective homomorphism identifies the left cosets of its kernel with its target. -/
private def kernelQuotientHomeomorph (f : A →ₜ* B) (ho : IsOpenMap f) (hs : Surjective f) :
    LeftQuotient f.toMonoidHom.ker ≃ₜ B := by
  let H := f.toMonoidHom.ker
  let g : LeftQuotient H → B := descend H f (by
    intro h x
    rw [map_mul, show f h.val = 1 from h.property, one_mul])
  have hg : g ∘ leftQuotientMap H = f := rfl
  let hquot := leftQuotient_isOpenQuotientMap H
  have hi : Injective g := by
    intro x y
    induction x using Quotient.inductionOn with
    | h a =>
      induction y using Quotient.inductionOn with
      | h b =>
        intro he
        change f a = f b at he
        apply Quotient.sound
        change QuotientGroup.rightRel H a b
        rw [QuotientGroup.rightRel_apply, MonoidHom.mem_ker]
        change f (b * a⁻¹) = 1
        rw [map_mul, map_inv, he, mul_inv_cancel]
  have hgs : Surjective (g ∘ leftQuotientMap H) := by rwa [hg]
  let e := Equiv.ofBijective g ⟨hi, hgs.of_comp⟩
  refine e.toHomeomorphOfContinuousOpen (hquot.continuous_comp_iff.mp ?_) (hquot.isOpenMap_iff.mpr ?_)
  · change Continuous (g ∘ leftQuotientMap H)
    rw [hg]
    exact f.continuous
  · change IsOpenMap (g ∘ leftQuotientMap H)
    rwa [hg]

/-- The scalar factor from Haar uniqueness converts the quotient average into
pushforward for the two specified Haar measures. -/
theorem exists_haarTestPushforward
    {A B : Type*} [CommGroup A] [CommGroup B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A] [IsTopologicalGroup B]
    [LocallyCompactSpace A] [LocallyCompactSpace B] [T2Space A] [T2Space B]
    [SecondCountableTopology A] [SecondCountableTopology B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
    (f : A →ₜ* B)
    (μ : Measure A) (ν : Measure B) [μ.IsHaarMeasure] [ν.IsHaarMeasure] :
    HaarTestPushforwardExists f μ ν := by
  intro ho hs
  let H := f.toMonoidHom.ker
  have hH : IsClosed (H : Set A) := isClosed_singleton.preimage f.continuous
  let : LocallyCompactSpace H := hH.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  let η : Measure H := haar
  let : η.IsHaarMeasure := inferInstanceAs (haar : Measure H).IsHaarMeasure
  let : η.Regular := inferInstanceAs (haar : Measure H).Regular
  let e := kernelQuotientHomeomorph f ho hs
  let : MeasurableSpace (LeftQuotient H) := borel (LeftQuotient H)
  let : BorelSpace (LeftQuotient H) := ⟨rfl⟩
  have he (x : A) : e (Quotient.mk (QuotientGroup.rightRel H) x) = f x := rfl
  obtain ⟨μQ, hμQ⟩ := compatibleMeasureExists H hH μ η
  let μB := Measure.map e μQ
  let : μQ.Regular := hμQ.regular
  let : μQ.IsOpenPosMeasure := hμQ.isOpenPosMeasure
  let : μB.Regular := Regular.map e
  let : μB.IsHaarMeasure := {
    toIsFiniteMeasureOnCompacts := inferInstance
    toIsOpenPosMeasure := e.continuous.isOpenPosMeasure_map e.surjective
    toIsMulLeftInvariant := ⟨fun y => by
      obtain ⟨x, rfl⟩ := hs y
      have hshift : (fun y : B => f x * y) ∘ e = e ∘ rightTranslate H x := by
        funext q
        induction q using Quotient.inductionOn with
        | h a =>
          change f x * e (Quotient.mk _ a) = e (Quotient.mk _ (a * x))
          rw [he, he, map_mul, mul_comm]
      change Measure.map (fun y : B => f x * y) (Measure.map e μQ) = Measure.map e μQ
      rw [Measure.map_map (measurable_const_mul _) e.continuous.measurable, hshift,
        ← Measure.map_map e.continuous.measurable (rightTranslate H x).continuous.measurable,
        (hμQ.right_invariant x).map_eq]⟩ }
  let c := haarScalarFactor μB ν
  have hc : c ≠ 0 := (haarScalarFactor_pos_of_isHaarMeasure μB ν).ne'
  have hμB : μB = c • ν := isMulLeftInvariant_eq_smul μB ν
  let R := quotientAverageRealLinear H hH η
  let Q := complexifyCompactMap R
  have hQ (h : C_c(A, ℂ)) : (Q h : LeftQuotient H → ℂ) = quotientAverage H η h :=
    complexifyCompactMap_eq_quotientAverage H η R (quotientAverageRealLinear_mk H hH η) h
      (integrable_subgroup_mul_of_hasCompactSupport H hH η h h.continuous h.hasCompactSupport)
  let P (h : C_c(A, ℂ)) : C_c(B, ℂ) := c • (Q h).comp e.symm.toCocompactMap
  have hP (h : C_c(A, ℂ)) (a : LeftQuotient H) :
      P h (e a) = c • quotientAverage H η h a := by
    change c • Q h (e.symm (e a)) = _
    rw [e.symm_apply_apply, hQ]
  refine ⟨P, ?_, ?_⟩
  · intro g
    let w := g.comp e.toCocompactMap
    obtain ⟨b, _, hb⟩ := realQuotientCompactNormalization H hH η
      (tsupport w) w.hasCompactSupport
    let h : C_c(A, ℂ) :=
      ⟨⟨fun x => (b x : ℂ) * (c⁻¹ • g (f x)),
        (Complex.continuous_ofReal.comp b.continuous).mul
          ((g.continuous.comp f.continuous).const_smul c⁻¹)⟩,
        (b.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right⟩
    refine ⟨h, ?_⟩
    ext y
    obtain ⟨x, rfl⟩ := hs y
    rw [← he x, hP, quotientAverage_mk, he]
    have hfx (k : H) : f (k.val * x) = f x := by
      rw [map_mul, show f k.val = 1 from k.property, one_mul]
    simp only [h, CompactlySupportedContinuousMap.coe_mk, ContinuousMap.coe_mk, hfx,
      integral_mul_const, integral_complex_ofReal]
    by_cases hw : leftQuotientMap H x ∈ tsupport w
    · rw [hb x hw, Complex.ofReal_one, one_mul, smul_inv_smul₀ hc]
    · have hzero : g (f x) = 0 := by
        change w (leftQuotientMap H x) = 0
        exact image_eq_zero_of_notMem_tsupport hw
      simp [hzero]
  · intro h q
    let j (x : A) := h x * q (f x)
    have hjc : Continuous j := h.continuous.mul (q.continuous.comp f.continuous)
    have hjs : HasCompactSupport j := h.hasCompactSupport.mul_right
    have hprod (a : LeftQuotient H) : quotientAverage H η j a =
        quotientAverage H η h a * q (e a) := by
      induction a using Quotient.inductionOn with
      | h x =>
        simp only [quotientAverage_mk, he]
        rw [← integral_mul_const]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun k => by
          have hk : f (k.val * x) = f x := by
            rw [map_mul, show f k.val = 1 from k.property, one_mul]
          change h (k.val * x) * q (f (k.val * x)) = h (k.val * x) * q (f x)
          rw [hk]
    calc
      (∫ y, P h y * q y ∂ν) =
          ∫ y, c • (quotientAverage H η h (e.symm y) * q y) ∂ν := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun y => by
          obtain ⟨a, rfl⟩ := e.surjective y
          change P h (e a) * q (e a) =
            c • (quotientAverage H η h (e.symm (e a)) * q (e a))
          rw [hP, e.symm_apply_apply, smul_mul_assoc]
      _ = ∫ y, quotientAverage H η h (e.symm y) * q y ∂μB := by
        rw [hμB, integral_smul_nnreal_measure]
        exact integral_smul (c : ℝ) _
      _ = ∫ a, quotientAverage H η h a * q (e a) ∂μQ := by
        rw [show μB = Measure.map e.toMeasurableEquiv μQ from rfl, integral_map_equiv]
        change (∫ a, quotientAverage H η h (e.symm (e a)) * q (e a) ∂μQ) = _
        simp only [e.symm_apply_apply]
      _ = ∫ x, h x * q (f x) ∂μ := by
        simp_rw [← hprod]
        exact hμQ.integral_formula j hjc hjs

end Langlands.QuotientIntegration
