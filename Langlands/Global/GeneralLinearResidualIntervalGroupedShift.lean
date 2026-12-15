import Langlands.Global.GeneralLinearResidualIntervalRegularShift
import Langlands.Global.GeneralLinearResidualIntervalPoleEntry
import Langlands.Global.GeneralLinearResidualDatumWeightedPlane

/-! # Plane shifts after summing the Weyl terms -/
noncomputable section
open Complex Langlands.Analysis MeasureTheory Set Submodule
open scoped ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.Global.GeneralLinearResidual

variable {r : ℕ} {V : Type} [MeasureSpace V]
local notation "Y" => (Fin r → ℝ)

/-- Pairing formed after combining all translated integrands on one plane. -/
def groupedPlanePairing (G : Y → Y → V → ℂ) (y z : Y) : ℂ := conj (∫ v, G y z v)

theorem groupedPlanePairing_sum {ι : Type} (S : Finset ι) (G : ι → Y → Y → V → ℂ)
    (hG : ∀ i ∈ S, ∀ y z, Integrable (G i y z)) :
    groupedPlanePairing (fun y z v => ∑ i ∈ S, G i y z v) = ∑ i ∈ S, groupedPlanePairing (G i) := by
  funext y z
  simp only [groupedPlanePairing, Finset.sum_apply, integral_finsetSum S (fun i hi => hG i hi y z),
    map_sum]

namespace HeightIntervalChart
variable (D : HeightIntervalChart r)
local notation "E" => IntervalCentreEuclideanSpace D.m D.d

theorem groupedPlanePairing_eq_sum {ι : Type} (S : Finset ι)
    (x : D.Centre) (τ : ι → Equiv.Perm (Fin r)) (K : ι → E → ℂ)
    (hK : ∀ i ∈ S, Integrable (K i)) {G : Y → Y → E → ℂ}
    (hG : ∀ y z, ∀ᵐ v, G y z v = ∑ i ∈ S, K i v * weylHeightTest (τ i) y z (D.planeParameter x v)) :
    groupedPlanePairing G = ∑ i ∈ S, D.planeEntry x (τ i) (K i) := by
  let H := fun i y z v => K i v * weylHeightTest (τ i) y z (D.planeParameter x v)
  have hi (i : ι) (hi : i ∈ S) (y z : Y) : Integrable (H i y z) := by
    have hc := (weylHeightTest_differentiable (τ i) y z).continuous.comp (D.continuous_planeParameter x)
    apply (hK i hi).mul_bdd hc.aestronglyMeasurable (c := ‖weylHeightTest (τ i) y z (D.planeParameter x 0)‖)
    filter_upwards with v
    apply le_of_eq
    apply norm_weylHeightTest_eq
    intro j
    simp [planeParameter, intervalArray]
  change groupedPlanePairing G = ∑ i ∈ S, groupedPlanePairing (H i)
  rw [← groupedPlanePairing_sum S H hi]
  funext y z
  exact congrArg (fun s : ℂ => conj s) (integral_congr_ae (hG y z))

theorem groupedPlanePairing_zero_mem {A : Prop} (hA : D.k = 1 → A) {ι : Type} (S : Finset ι)
    (τ : ι → Equiv.Perm (Fin r)) (K : ι → E → ℂ) (hK : ∀ i ∈ S, Integrable (K i))
    {G : Y → Y → E → ℂ}
    (hG : ∀ y z, ∀ᵐ v, G y z v = ∑ i ∈ S, K i v * weylHeightTest (τ i) y z (D.planeParameter 0 v)) :
    groupedPlanePairing G ∈ intervalGramSpan r A := by
  rw [D.groupedPlanePairing_eq_sum S 0 τ K hK hG]
  exact Submodule.sum_mem _ fun i hi => D.planeEntry_zero_mem hA (τ i) (hK i hi)

end HeightIntervalChart

variable {k : ℕ} {m d : Fin k → ℕ} {u : IntervalCentreEuclideanSpace m d}

theorem groupedPlanePairing_regular {hu : ‖u‖ = 1} {b a : ℝ} (hba : b ≤ a)
    {g : Y → Y → (ℝ ∙ u)ᗮ → ℂ → ℂ} (hg : ∀ y z, IsRegularIntervalStrip hu b a (g y z)) :
    groupedPlanePairing (fun y z => intervalCentreWallIntegrand hu (g y z) a) =
      groupedPlanePairing (fun y z => intervalCentreWallIntegrand hu (g y z) b) := by
  funext y z
  exact congrArg (fun s : ℂ => conj s) ((hg y z).integral_eq hba)

theorem groupedPlanePairing_shift (hm : ∀ i, 0 < m i) (x : IntervalCentreSpace m d)
    {t : Fin k} (ht : m t = 1) (hu : ‖u‖ = 1)
    {c : ℝ} (hc : 0 < c) (hdir : ∀ h ≠ t, intervalCentreDifference hm t h u = c)
    (S : Finset (Fin k)) (htS : t ∉ S) (hsep : Set.InjOn x.val S)
    (hclose : ∀ i ∈ S, ∀ j ∈ S, |x.val i - x.val j| < 1 / 2)
    {b a : ℝ} (hba : b ≤ a) (g : Y → Y → (ℝ ∙ u)ᗮ → ℂ → ℂ)
    (hrank : ∀ h : S, d t = d h)
    (hcross : ∀ h ∈ S, b < (singletonLinePole hm x t c h 0).re ∧
      (singletonLinePole hm x t c h 0).re < a)
    (hg : ∀ y z, IsRegularIntervalStrip hu b a (g y z)) :
    let F := fun y z (w : (ℝ ∙ u)ᗮ) ζ => g y z w ζ / ∏ h ∈ S, singletonLineFactor hm x u t h w ζ
    let K := fun (h : S) y z (v : (ℝ ∙ intervalCentreDifferenceUnitNormal hm (hrank h))ᗮ) =>
      singletonPlaneResidueCoefficient hm x t hu c S (g y z) h v
    groupedPlanePairing (fun y z => intervalCentreWallIntegrand hu (F y z) a) =
      groupedPlanePairing (fun y z => intervalCentreWallIntegrand hu (F y z) b) + (2 * Real.pi : ℂ) •
        ∑ h ∈ S.attach, (√((m t : ℝ) * (m h : ℝ) / ((m t : ℝ) + (m h : ℝ))) : ℂ) •
          groupedPlanePairing (K h) := by
  intro F K
  funext y z
  obtain ⟨h₁, h₂, h₃⟩ := hg y z
  have hs := integral_singletonPlaneShift_of_decay hm x ht hu hc hdir S htS hsep hclose
    hba (g y z) hrank hcross h₁ h₂ h₃
  have he : ∀ A B D : ℂ, I * A - I * B = (2 * Real.pi : ℂ) * I * D →
      conj A = conj B + (2 * Real.pi : ℂ) * conj D := by
    intro A B D h
    have eq : A = B + (2 * Real.pi : ℂ) * D := by
      apply mul_left_cancel₀ I_ne_zero
      linear_combination h
    rw [eq, map_add, map_mul, map_mul, map_ofNat, Complex.conj_ofReal]
  have e := he _ _ _ hs
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, groupedPlanePairing,
    F, K, Complex.real_smul, map_sum, map_mul, Complex.conj_ofReal] at e ⊢
  exact e

theorem groupedPlanePairing_join {n : ℕ} {m d : Fin (n + 1) → ℕ}
    (hm : ∀ i, 0 < m i) (t : Fin (n + 1)) (h : Fin n) (hrank : d t = d (t.succAbove h))
    (K : Y → Y → (ℝ ∙ intervalCentreDifferenceUnitNormal hm hrank)ᗮ → ℂ) :
    groupedPlanePairing K = groupedPlanePairing (fun y z v => K y z (intervalCentreJoinIsometry hm t h hrank v)) := by
  let e := intervalCentreJoinIsometry hm t h hrank
  have he : MeasurableEmbedding e := e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  funext y z
  unfold groupedPlanePairing
  rw [← e.measurePreserving.integral_comp he (K y z)]

end Langlands.Global.GeneralLinearResidual
