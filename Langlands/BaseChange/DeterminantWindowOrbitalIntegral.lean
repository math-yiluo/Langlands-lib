import Langlands.BaseChange.CentralQuotientWindowMeasure
import Langlands.BaseChange.DeterminantWindow
import Langlands.BaseChange.OrbitalIntegral
import Langlands.BaseChange.SupercuspidalCutoffCoefficient

/-! # Comparing windowed and ordinary orbital integrals -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory QuotientIntegration TraceFormula SupercuspidalCutoff

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

/-- Over the base field, the norm in the determinant window is the identity. -/
theorem determinantWindow_self_apply (x : GeneralLinear n F) :
    determinantWindow F n x = if 0 ≤ detOrd x ∧ detOrd x < n then 1 else 0 := by
  simp only [determinantWindow, Algebra.norm_self, MonoidHom.id_apply, Set.indicator_apply,
    Set.mem_ofPred_eq, Set.mem_Ico, detOrd]
  rfl

variable [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]

/-- For a compactly supported windowed orbit function, its integral over `GL_n(F)` is
the ordinary orbital integral times the centralizer Haar mass in the determinant window. -/
def DeterminantWindowOrbitalIntegralStatement (γ : GeneralLinear n F)
    (μ : Measure (GeneralLinear n F))
    (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
    (νγ : Measure (LeftQuotient (glCentralizer γ))) : Prop :=
  0 < n → IsCompatible (glCentralizer γ) μ μγ νγ →
    ∀ (f : GeneralLinear n F → ℂ), Continuous f →
      HasCompactSupport (fun x => determinantWindow F n x * f (x⁻¹ * γ * x)) →
      (∫ x, determinantWindow F n x * f (x⁻¹ * γ * x) ∂μ) =
        (μγ.real {h : glCentralizer γ | 0 ≤ detOrd h.val ∧ detOrd h.val < n}) •
          orbitalIntegral γ νγ f

/-- Weil integration gives the windowed orbital integral formula. -/
theorem determinantWindowOrbitalIntegral (γ : GeneralLinear n F)
    (μ : Measure (GeneralLinear n F))
    (μγ : Measure (glCentralizer γ)) [μγ.IsHaarMeasure] [μγ.IsMulRightInvariant]
    (νγ : Measure (LeftQuotient (glCentralizer γ))) :
    DeterminantWindowOrbitalIntegralStatement γ μ μγ νγ := by
  intro hn hν f hf hc
  let w : glCentralizer γ →* Multiplicative ℤ :=
    { toFun := fun h => Multiplicative.ofAdd (detOrd h.val)
      map_one' := Multiplicative.toAdd.injective detOrd_one
      map_mul' := fun a b => Multiplicative.toAdd.injective (detOrd_mul a.val b.val) }
  have hw : Measurable fun h => (w h).toAdd :=
    (isLocallyConstant_detOrd.continuous.comp continuous_subtype_val).measurable
  have hm (c : ℤ) : MeasurableSet (degreeWindow w n c) :=
    hw (MeasurableSet.of_discrete (s := Set.Ico c (c + n)))
  let s : glCentralizer γ := ⟨centralUniformizer, by
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
    exact (Subgroup.mem_center_iff.mp centralUniformizer_mem_center γ).symm⟩
  have hs : (w s).toAdd = n := detOrd_centralUniformizer
  have hmass (c : ℤ) : μγ.real (degreeWindow w n c) = μγ.real (degreeWindow w n 0) := by
    change (μγ (degreeWindow w n c)).toReal = (μγ (degreeWindow w n 0)).toReal
    have h := measure_inter_degreeWindow_eq w hw hn hs μγ MeasurableSet.univ
      (fun _ _ => Iff.rfl) c 0
    rw [Set.univ_inter, Set.univ_inter] at h
    rw [h]
  let k : GeneralLinear n F → ℂ :=
    fun x => determinantWindow F n x * f (x⁻¹ * γ * x)
  have hk : Continuous k := (isLocallyConstant_determinantWindow (F := F) n).continuous.mul
    (hf.comp ((continuous_inv.mul continuous_const).mul continuous_id))
  have havg (q : LeftQuotient (glCentralizer γ)) :
      quotientAverage (glCentralizer γ) μγ k q =
        (μγ.real (degreeWindow w n 0)) • twistedOrbitFunction (MonoidHom.id _) γ f q := by
    induction q using Quotient.inductionOn with
    | h x =>
      rw [quotientAverage_mk, twistedOrbitFunction_mk, MonoidHom.id_apply]
      have hval (h : glCentralizer γ) :
          k (h.val * x) = (degreeWindow w n (-detOrd x)).indicator
            (fun _ => f (x⁻¹ * γ * x)) h := by
        have hconj := twistedConj_left_mul (MonoidHom.id _) γ h x
        simp only [MonoidHom.id_apply] at hconj
        dsimp only [k]
        rw [hconj, determinantWindow_self_apply]
        have hmem :
            (0 ≤ detOrd (h.val * x) ∧ detOrd (h.val * x) < n) ↔
              h ∈ degreeWindow w n (-detOrd x) := by
          rw [detOrd_mul]
          change _ ↔ -detOrd x ≤ detOrd h.val ∧ detOrd h.val < -detOrd x + n
          omega
        by_cases hwin : h ∈ degreeWindow w n (-detOrd x)
        · rw [ite_eq_left (hmem.mpr hwin), Set.indicator_of_mem hwin, one_mul]
        · rw [ite_eq_right (fun h' => hwin (hmem.mp h')),
            Set.indicator_of_notMem hwin, zero_mul]
      simp_rw [hval, integral_indicator_const _ (hm _), hmass]
  have hset : {h : glCentralizer γ | 0 ≤ detOrd h.val ∧ detOrd h.val < n} =
      degreeWindow w n 0 := by
    ext h
    simp [degreeWindow, w]
  rw [hset]
  change (∫ x, k x ∂μ) = (μγ.real (degreeWindow w n 0)) • orbitalIntegral γ νγ f
  rw [← hν.integral_formula k hk hc]
  simp_rw [havg, integral_smul, orbitalIntegral, twistedOrbitalIntegral]

end Langlands.BaseChange
