import Langlands.Global.OrbitRectangleExistence
import Langlands.Analysis.Local.ModularCharacterTriviality

/-! # The modular character on an orbit stabilizer -/

noncomputable section
set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Pointwise

namespace Langlands.Global.WeilSiegel

variable {H K X : Type*} [Group H] [TopologicalSpace H] [T2Space H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]

omit [T2Space H] in
private theorem leftInvariant_integral (ρ μ : Measure H) [SFinite ρ] [ρ.IsMulLeftInvariant]
    [μ.IsHaarMeasure] {s : Set H} (hs : MeasurableSet s) (h0 : μ s ≠ 0) (hf : μ s ≠ ∞)
    (f : H → ℝ≥0∞) (hm : Measurable f) :
    ρ s * (∫⁻ y, f y⁻¹ / μ ((· * y⁻¹) ⁻¹' s) ∂μ) = ∫⁻ x, f x ∂ρ := by
  let g := fun y : H => f y⁻¹ / μ ((· * y⁻¹) ⁻¹' s)
  have hg : Measurable g :=
    (hm.comp measurable_inv).div ((measurable_measure_mul_right μ hs).comp measurable_inv)
  rw [measure_mul_lintegral_eq ρ μ hs g hg]
  apply lintegral_congr
  intro x
  have hfin : μ ((· * x) ⁻¹' s) ≠ ∞ := by
    rw [← Measure.map_apply (measurable_mul_const x) hs,
      Langlands.ModularCharacter.map_mul_right_eq_smul μ, Measure.coe_nnreal_smul_apply]
    exact ENNReal.mul_ne_top ENNReal.coe_ne_top hf
  simp only [g, inv_inv, ENNReal.mul_div_cancel (measure_mul_right_ne_zero μ h0 x) hfin]

omit [T2Space H] in
private theorem modular_eq_one (ρ μ : Measure H) [SFinite ρ] [ρ.IsMulLeftInvariant]
    [μ.IsHaarMeasure] {s : Set H} (hs : MeasurableSet s) (h0 : μ s ≠ 0) (hf : μ s ≠ ∞)
    (hρ : ρ s ≠ 0) (hfin : ρ s ≠ ∞) (g : H) (hg : ρ ((· * g) ⁻¹' s) = ρ s) :
    modularCharacter g = 1 := by
  let t := (· * g) ⁻¹' s
  have ht := (measurable_mul_const g) hs
  have h := leftInvariant_integral ρ μ hs h0 hf (t.indicator (fun _ => 1)) (measurable_one.indicator ht)
  have h' := leftInvariant_integral μ μ hs h0 hf (t.indicator (fun _ => 1)) (measurable_one.indicator ht)
  rw [lintegral_indicator ht, setLIntegral_one, hg] at h
  have e := (ENNReal.mul_right_inj hρ hfin).mp (h.trans (mul_one _).symm)
  rw [lintegral_indicator ht, setLIntegral_one, e, mul_one,
    ← Measure.map_apply (measurable_mul_const g) hs,
    Langlands.ModularCharacter.map_mul_right_eq_smul μ, Measure.coe_nnreal_smul_apply] at h'
  exact ENNReal.coe_eq_one.mp ((ENNReal.mul_left_inj h0 hf).mp (h'.symm.trans (one_mul _).symm))

variable [Group K] [TopologicalSpace K] [LocallyCompactSpace K] [SigmaCompactSpace K]
    [MeasurableSpace K] [BorelSpace K] [MeasurableMul K]
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (j : K →* H) (κ : Measure K) (ξ : Measure X)

/-- The measure obtained by integration over left translates of an orbit section. -/
def orbitSectionMeasure (c : X → H) : Measure H :=
  (κ.prod ξ).map (fun z => j z.1 * c z.2)

variable [SFinite κ] [SFinite ξ] [κ.IsMulLeftInvariant] [κ.IsMulRightInvariant]
    [IsFiniteMeasureOnCompacts κ] [IsFiniteMeasureOnCompacts ξ]

/-- An invariant measure on a conull orbit of a unimodular stabilizer forces
triviality of the ambient modular character on the stabilizer. -/
theorem modularCharacter_stabilizer (p : H → X) (hκ : κ ≠ 0) (hξ : ξ ≠ 0)
    (hj : Continuous j) (hi : Function.Injective j) (hp : Continuous p)
    (hr : ∀ᵐ x ∂ξ, x ∈ range p) (hfix : ∀ k y, p (j k * y) = p y)
    (hfib : ∀ y z, p y = p z → ∃ k, y = j k * z)
    (ht : ∀ g, ∃ T : X → X, MeasurePreserving T ξ ξ ∧ ∀ y, p (y * g) = T (p y))
    (k : K) : modularCharacter (j k) = 1 := by
  let μ : Measure H := haar
  obtain ⟨R,E,W,hR,hRm,hW,h0,hf,ha,hb⟩ := exists_positive_orbitRectangle j p μ.inv κ ξ
    (by simpa only [Ne, ← Measure.measure_univ_eq_zero, inv_apply, inv_univ] using
      (show μ ≠ 0 from NeZero.ne _)) hκ hξ hj hi hp hr hfix hfib
  obtain ⟨c,hc,hpc⟩ := exists_measurable_orbit_section p hp
  have hsec : IsInvariantOrbitSection j ξ p c :=
    ⟨hp.measurable,hc,hr.mono hpc,hfix,hfib,ht⟩
  let ρ := orbitSectionMeasure j κ ξ c
  have : SFinite ρ := by unfold ρ orbitSectionMeasure; infer_instance
  have : ρ.IsMulRightInvariant := hsec.rightInvariant j κ ξ p c hj.measurable
  have hm : Measurable (fun z : K × X => j z.1 * c z.2) :=
    (hj.measurable.comp measurable_fst).mul (hc.comp measurable_snd)
  have hρ : ρ.inv R⁻¹ = κ E * ξ W := by
    rw [Measure.inv_apply, inv_inv]
    exact (Measure.map_apply hm hRm).trans (hR.product_mass j p R E W κ ξ hj.measurable hRm hW c hsec)
  rw [Measure.inv_apply] at h0 hf
  refine modular_eq_one ρ.inv μ hRm.inv h0 hf (hρ.trans_ne ha) (hρ.trans_ne hb) (j k) ?_
  rw [Measure.inv_apply,Measure.inv_apply,inv_inv]
  have he : ((· * j k) ⁻¹' R⁻¹)⁻¹ = (j k⁻¹ * ·) ⁻¹' R := by
    ext x
    simp
  rw [he]
  unfold ρ orbitSectionMeasure
  rw [Measure.map_apply hm ((measurable_const_mul _) hRm), Measure.map_apply hm hRm,
    prod_apply_symm (hm ((measurable_const_mul _) hRm)),prod_apply_symm (hm hRm)]
  apply lintegral_congr
  intro x
  conv_rhs => rw [← measure_preimage_mul κ k⁻¹]
  apply congrArg κ
  ext u
  change (j k⁻¹ * (j u * c x) ∈ R) ↔ (j (k⁻¹ * u) * c x ∈ R)
  rw [map_mul,mul_assoc]

end Langlands.Global.WeilSiegel
