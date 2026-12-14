import Langlands.Global.FiberApproximation
import Langlands.Global.HermitianFrameCoarea

/-! # Localizing a quotient density to recover a finite density -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory NumberField Set Langlands.Shimura
open scoped CompactlySupported

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
open Langlands.Automorphic.CuspidalWhittaker

/-- Take the real part of a marginal of a continuous compactly supported complex density. -/
theorem HasRealTestDensity.of_marginal {X V Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology Y] [T2Space Y]
    [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V] [T2Space V] [LocallyCompactSpace V]
    {μ : Measure X} {ρ : Measure Y} {dv : Measure V}
    [IsFiniteMeasureOnCompacts dv] [SFinite dv] [IsFiniteMeasureOnCompacts ρ] [SFinite ρ]
    {w : C_c(X, ℝ)} {q : X → Y} {H : V × Y → ℂ} (hc : Continuous H) (hs : HasCompactSupport H)
    (h : ∀ k : Y → ℝ, Continuous k → (∫ x, ((w x * k (q x) : ℝ) : ℂ) ∂μ) =
      ∫ p, H p * k p.2 ∂dv.prod ρ) : HasRealTestDensity q μ ρ w := by
  let D := fun y => ∫ v, H (v,y) ∂dv
  have hDc : Continuous D :=
    (continuous_fiber_integral (fun _ : Unit => dv) (fun _ _ _ => continuous_const)
      (H ∘ Prod.swap) (hc.comp continuous_swap) (hs.comp_homeomorph (Homeomorph.prodComm Y V))).comp
        (continuous_id'.prodMk (continuous_const (y := ())))
  have hDs : HasCompactSupport D := by
    apply HasCompactSupport.of_support_subset_isCompact (hs.isCompact.image continuous_snd)
    intro y hy
    by_contra he
    apply hy
    apply integral_eq_zero_of_ae
    exact ae_of_all _ fun v => by
      by_contra hne
      exact he ⟨(v,y),subset_tsupport _ hne,rfl⟩
  refine ⟨⟨⟨fun y => (D y).re,Complex.continuous_re.comp hDc⟩,
    hDs.comp_left (g := Complex.re) rfl⟩,fun k hk => ?_⟩
  have hi := (hc.mul (Complex.continuous_ofReal.comp (hk.comp continuous_snd))).integrable_of_hasCompactSupport
    (μ := dv.prod ρ) hs.mul_right
  have hj := (hDc.mul (Complex.continuous_ofReal.comp hk)).integrable_of_hasCompactSupport
    (μ := ρ) hDs.mul_right
  have he := h k hk
  erw [integral_complex_ofReal, integral_prod_symm _ hi] at he
  simp only [Pi.mul_apply, Function.comp_apply, integral_mul_const] at he
  have hr := congrArg Complex.re he
  erw [Complex.ofReal_re, ← RCLike.re_eq_complex_re, ← integral_re hj] at hr
  change _ = ∫ y, (D y).re * k y ∂ρ
  simpa only [Pi.mul_apply, Function.comp_apply, RCLike.re_eq_complex_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] using hr

variable {r : ℕ}
local notation "Af" => FiniteAdeles ℚ
local notation "V" => (Fin r → ℝ)
local notation "Y" => (Fin r → Af)
local notation "η" => matrixQuotientHaar ℚ 1 r
private local instance : CompactSpace (AdeleQuotient ℚ) := compactSpace_adeleQuotient ℚ
private local instance : MeasurableSpace (RowQuotient ℚ r) := borel _
private local instance : BorelSpace (RowQuotient ℚ r) := ⟨rfl⟩
private local instance : T2Space (RowQuotient ℚ r) :=
  inferInstanceAs (T2Space (Fin 1 → Fin r → AdeleQuotient ℚ))
private local instance : MeasurableSpace (RowVector ℚ r) := borel _
private local instance : BorelSpace (RowVector ℚ r) := ⟨rfl⟩
private local instance : MeasurableSpace Af := borel _
private local instance : BorelSpace Af := ⟨rfl⟩
private local instance : T2Space Af := Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ

/-- A cutoff whose nonzero locus meets each rational row orbit at most once. -/
def IsSeparatedRowCutoff (W : RowVector ℚ r → ℂ) : Prop :=
  Continuous W ∧ HasCompactSupport W ∧ ∀ z, W z ≠ 0 → ∀ t : RatRow ℚ r, t ≠ 0 →
    W (ratRow ℚ r t + z) = 0

theorem IsSeparatedRowCutoff.periodization_eq {W : RowVector ℚ r → ℂ}
    (hW : IsSeparatedRowCutoff W) (k : RowVector ℚ r → ℂ) {z : RowVector ℚ r} (hz : W z = 1) :
    periodization ℚ r (fun x => W x * k x) z = k z := by
  rw [periodization,tsum_eq_single 0]
  · simp [ratRow_zero,hz]
  · intro t ht
    rw [hW.2.2 z (by simp [hz]) t ht,zero_mul]

set_option maxHeartbeats 600000 in
/-- A quotient density of a product with a normalized real test yields a density
on the finite levels if a separated cutoff is one throughout the image of the test. -/
theorem IsSeparatedRowCutoff.finite_density {W : RowVector ℚ r → ℂ}
    (hW : IsSeparatedRowCutoff W) {T X : Type*} [MeasurableSpace T] [TopologicalSpace X]
    [MeasurableSpace X] {dt : Measure T} {μ : Measure X} [SFinite dt] [SFinite μ]
    {dv : Measure V} {ρ : Measure Y} [dv.IsAddHaarMeasure] [ρ.IsAddHaarMeasure]
    (hj : MeasurePreserving (joinRow r) (dv.prod ρ) (rectangleMeasure ℚ 1 r))
    (p : T → V) (q : X → Y) (f : T → ℂ) (w : C_c(X, ℝ)) (hf : ∫ t, f t ∂dt = 1)
    (hw : ∀ t x, f t ≠ 0 → w x ≠ 0 → W (joinRow r (p t,q x)) = 1)
    (D : C(RowQuotient ℚ r, ℂ))
    (hD : ∀ g : C(RowQuotient ℚ r, ℂ), (∫ y, D y * g y ∂η) =
      ∫ z, f z.1 * (w z.2 : ℂ) * g (matrixQuotientMap (joinRow r (p z.1,q z.2))) ∂dt.prod μ) :
    HasRealTestDensity q μ ρ w := by
  let H := fun z => D (matrixQuotientMap (joinRow r z)) * W (joinRow r z)
  have hH : Continuous H := ((D.continuous.comp (continuous_matrixQuotientMap ℚ r)).mul
    hW.1).comp (joinRow r).continuous
  have hHs : HasCompactSupport H := (hW.2.1.comp_homeomorph (joinRow r).toHomeomorph).mul_left
  apply HasRealTestDensity.of_marginal (dv := dv) hH hHs
  intro k hk
  let K := fun z => (k ((joinRow r).symm z).2 : ℂ)
  have hK : Continuous K := Complex.continuous_ofReal.comp (hk.comp (joinRow r).symm.continuous.snd)
  let G := fun z => W z * K z
  have hc : Continuous G := hW.1.mul hK
  have hs : HasCompactSupport G := hW.2.1.mul_right
  let g := quotientPeriodization ℚ r G hc (rowDominated_of_compact hc hs)
  calc
    _ = ∫ z, f z.1 * ((w z.2 * k (q z.2) : ℝ) : ℂ) ∂dt.prod μ := by
      rw [integral_prod_mul f (fun x => ((w x * k (q x) : ℝ) : ℂ)),hf,one_mul]
    _ = ∫ y, D y * g y ∂η := by
      rw [hD g]
      apply integral_congr_ae
      refine ae_of_all _ fun z => ?_
      by_cases ht : f z.1 = 0
      · simp [ht]
      by_cases hx : w z.2 = 0
      · simp [hx]
      simp only [g, G]
      rw [quotientPeriodization_mk,hW.periodization_eq K (hw _ _ ht hx)]
      simp [K,mul_assoc]
    _ = ∫ z, D (matrixQuotientMap z) * G z ∂rectangleMeasure ℚ 1 r :=
      integral_weighted_periodization D G hc hs
    _ = _ := by
      rw [← hj.map_eq, integral_map (f := fun z => D (matrixQuotientMap z) * G z) hj.measurable.aemeasurable
        (((D.continuous.comp (continuous_matrixQuotientMap ℚ r)).mul hc).aestronglyMeasurable)]
      simp [H,G,K,mul_assoc]

end Langlands.Global.WeilSiegel
