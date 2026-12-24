import Langlands.Stabilization.Conventions.TamagawaMeasure

/-! # The reciprocal height covolume in the norm-one mass -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.Conventions

open Global Global.AdelicGroupPoints GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Elliptic Geometric.Descent

namespace TamagawaMeasure

theorem covolume_eq {r : ℕ} (dx : Measure (Fin r → ℝ)) [dx.IsAddHaarMeasure] :
    heightCovolume dx = (Measure.addHaarScalarFactor dx volume : ℝ) := by
  let b := Measure.addHaarScalarFactor dx volume
  have h : dx = b • volume := Measure.isAddLeftInvariant_eq_smul _ _
  change heightCovolume dx = (b : ℝ)
  rw [heightCovolume, ZLattice.covolume_eq_measure_fundamentalDomain _ _
    (ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ (Fin r)) dx),
    ZSpan.fundamentalDomain_pi_basisFun, h, measureReal_nnreal_smul_apply, measureReal_def,
    Real.volume_pi_Ico (a := fun _ : Fin r => 0) (b := fun _ => 1)]
  simp

theorem covolume_pos {r : ℕ} (dx : Measure (Fin r → ℝ)) [dx.IsAddHaarMeasure] :
    0 < heightCovolume dx := by
  rw [covolume_eq]
  exact_mod_cast Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure dx volume

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The section is only required to recover the log coordinates. -/
theorem splits_iff (m : AdelicVolume F G) (dx : Measure (Fin m.rank → ℝ)) [dx.IsAddHaarMeasure]
    (ds : Measure (normOneSubgroup F G)) [SFinite ds] (a : ℝ≥0) :
    SplitsAdelic m dx ds (a • m.full) ↔
      ds = (a / Measure.addHaarScalarFactor dx volume) • m.normOne := by
  let := m.affine
  let := m.finiteType
  let := m.haarOne
  let b := Measure.addHaarScalarFactor dx volume
  have hb : 0 < b := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have hdx : dx = b • volume := Measure.isAddLeftInvariant_eq_smul _ _
  let J := fun p : (Fin m.rank → ℝ) × normOneSubgroup F G => m.lift p.1 * p.2.val
  have hc : Continuous J :=
    (m.continuous.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
  have hv (p : (Fin m.rank → ℝ) × normOneSubgroup F G) (i : Fin m.rank) :
      dualEval F G (m.basis i) (characterLog F G (J p)) = p.1 i := by
    rw [show J p = m.lift p.1 * p.2.val from rfl, characterLog_mul,
      (characterLog_eq_zero_iff F G _).mpr p.2.property, add_zero, m.coordinates]
  have he : MeasurableEmbedding J := by
    apply hc.measurableEmbedding
    rintro ⟨v, x⟩ ⟨w, y⟩ h
    have hvw : v = w := by
      funext i
      exact (hv (v, x) i).symm.trans (by rw [h, hv])
    subst w
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel h))
  let s := (a / b) • m.normOne
  have hprod : (dx.prod s).map J = a • m.full := by
    unfold s
    rw [Measure.prod_smul_right, hdx, Measure.prod_smul_left, smul_smul, div_mul_cancel₀ _ hb.ne',
      Measure.map_smul _ he.measurable.aemeasurable]
    exact congrArg (a • ·) m.product.symm
  change (dx.prod ds).map J = a • m.full ↔ ds = s
  constructor
  · intro h
    have heq := he.map_injective (h.trans hprod.symm)
    ext E
    apply (ENNReal.mul_right_inj (Metric.measure_closedBall_pos dx 0 zero_lt_one).ne'
      measure_closedBall_lt_top.ne).mp
    rw [← Measure.prod_prod, ← Measure.prod_prod, heq]
  · rintro rfl
    exact hprod

theorem quotient_smul (m : AdelicVolume F G) (c : ℝ≥0) :
    rationalFibreMeasure m (c • m.normOne) = c • m.quotient := by
  let := m.affine
  let := m.finiteType
  unfold rationalFibreMeasure AdelicVolume.quotient LeftCosetSpace.discreteQuotientMeasure
    LeftCosetSpace.quotientMeasure
  rw [Measure.restrict_smul, Measure.map_smul]
  exact (LeftCosetSpace.measurable_mk _).aemeasurable

theorem mass (m : AdelicVolume F G) (dx : Measure (Fin m.rank → ℝ)) [dx.IsAddHaarMeasure]
    (ds : Measure (normOneSubgroup F G)) [SFinite ds] (h : SplitsAdelic m dx ds m.full) :
    (rationalFibreMeasure m ds).real Set.univ = (heightCovolume dx)⁻¹ * m.covolume := by
  have he := (splits_iff m dx ds 1).mp (by simpa only [one_smul] using h)
  rw [he, quotient_smul, measureReal_nnreal_smul_apply, one_div, NNReal.coe_inv, covolume_eq]
  rfl

theorem recover (c : Choice F G) (m : AdelicVolume F G) (hc : KottwitzVolume c m)
    (dx : Measure (Fin m.rank → ℝ)) [dx.IsAddHaarMeasure]
    (ds : Measure (normOneSubgroup F G)) [SFinite ds] (h : SplitsAdelic m dx ds m.full) :
    ((heightCovolume dx * (rationalFibreMeasure m ds).real Set.univ : ℝ) : ℂ) =
      (tamagawaFactor c : ℂ) := by
  have he : m.covolume = (tamagawaFactor c : ℝ) := hc
  rw [mass m dx ds h, mul_inv_cancel_left₀ (covolume_pos dx).ne', he]
  norm_cast

end TamagawaMeasure

open TamagawaMeasure in
theorem tamagawaMeasure : TamagawaMeasureStatement := by
  intro F _ _ G
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m dx _ b
    let := m.affine
    let := m.finiteType
    let := m.haar
    refine ⟨covolume_pos dx, covolume_eq dx, ?_⟩
    intro dg _ a ds _
    have ha : dg = a • m.full := Measure.isMulLeftInvariant_eq_smul _ _
    have hs : SplitsAdelic m dx ds dg ↔ ds = (a / b) • m.normOne := by
      rw [ha]
      exact splits_iff m dx ds a
    refine ⟨hs, fun h => ?_⟩
    have hq := (congrArg (rationalFibreMeasure m) (hs.mp h)).trans (quotient_smul m _)
    refine ⟨hq, ?_⟩
    rw [hq, measureReal_nnreal_smul_apply, NNReal.coe_div, covolume_eq]
    rfl
  · intro c m hc dx _ ds _ h
    rw [mass m dx ds h, show m.covolume = (tamagawaFactor c : ℝ) from hc]
  · intro c m hc dx _ ds _ h
    rw [mass m dx ds h, show m.covolume = _ from hc]
  · intro Q hQ S x q c d m n hc hd dx _ dy _ ds _ dt _ h k
    rw [recover c m hc dx ds h, recover d n hd dy dt k]
    rfl

end Langlands.Stabilization.Conventions
