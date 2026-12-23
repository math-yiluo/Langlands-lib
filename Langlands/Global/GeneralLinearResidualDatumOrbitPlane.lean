import Langlands.Global.GeneralLinearResidualDatumSymmetry
import Langlands.Global.GeneralLinearResidualPairedProbe

/-! # Stabilizer sums on vertical planes -/
noncomputable section
open MeasureTheory
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.Global.GeneralLinearResidual
variable {α : Type*} {b : ℕ} {L : Fin b → α} {s : Fin b → ℂ} {d : Fin b → ℕ}
local notation "Z" => (Fin b → ℂ)
local notation "W" => Equiv.Perm (Fin b)

theorem pairedProbe_comp (K : ℝ) (p : ℕ) (a : ℝ × ℕ) {τ : W} (hτ : reflectedHeight s ∘ τ = s)
    (e : datumStabilizer L s) (z : Z) :
    pairedProbe s K p a τ (z ∘ e.val) = pairedProbe s K p a τ z := by
  have he : s ∘ e.val = s := funext fun i => (e.property i).2
  have h : reflectedHeight s ∘ (e.val * τ : W) = s := by
    change reflectedHeight (s ∘ e.val) ∘ τ = s
    rw [he, hτ]
  unfold pairedProbe
  dsimp only
  rw [heightConcentration_comp _ _ _ _ _ he,
    show reflectedHeight (z ∘ e.val) ∘ τ = reflectedHeight z ∘ (e.val * τ : W) from rfl,
    heightConcentration_reflected _ _ _ _ h hτ]

private theorem comp_mem_centre (hr : ∀ i j, d i = d j) (e : W) (x : DatumCentreSpace d) :
    x.val ∘ e ∈ DatumCentreSpace d := by
  have hx := x.property
  rw [LinearMap.mem_ker, intervalCentreForm_apply] at hx ⊢
  rw [← Equiv.sum_comp e] at hx
  simpa only [Function.comp_apply, show ∀ i, d (e i) = d i from fun i => hr _ _] using hx

private def centrePerm (hr : ∀ i j, d i = d j) (e : W) : DatumCentreSpace d ≃ₗ[ℝ] DatumCentreSpace d where
  toFun x := ⟨x.val ∘ e, comp_mem_centre hr e x⟩
  invFun x := ⟨x.val ∘ e.symm, comp_mem_centre hr e.symm x⟩
  left_inv x := Subtype.ext (funext fun i => congrArg x.val (e.apply_symm_apply i))
  right_inv x := Subtype.ext (funext fun i => congrArg x.val (e.symm_apply_apply i))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

namespace HeightIntervalChart
variable (D : HeightIntervalChart b)
local notation "E" => IntervalCentreEuclideanSpace D.m D.d

/-- Each coordinate permutation in the stabilizer is realized on the plane
by a real linear isometry in the imaginary directions. -/
def HasOrbitIsometries (x : D.Centre) (L : Fin b → α) (s : Z) : Prop :=
  ∀ e : datumStabilizer L s, ∃ R : E ≃ₗᵢ[ℝ] E, ∀ v,
    D.planeParameter x (R v) = D.planeParameter x v ∘ e.val

theorem singleton_orbit_isometries (hb : 0 < b) (hr : ∀ i j, d i = d j)
    (x : DatumCentreSpace d) (hx : ∀ e : datumStabilizer L s, ∀ i, x.val (e.val i) = x.val i) :
    (datumSingletonChart d hb).HasOrbitIsometries x L s := by
  intro e
  let u := datumSingletonEquiv d
  let R := (u.symm.trans (centrePerm hr e.val)).trans u
  have hn (v) : ‖R v‖ = ‖v‖ := by
    obtain ⟨y,rfl⟩ := u.surjective v
    change ‖u (centrePerm hr e.val (u.symm (u y)))‖ = ‖u y‖
    rw [LinearEquiv.symm_apply_apply]
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [u, datumSingletonEquiv, norm_sq_intervalCentreEuclideanEquiv]
    exact Equiv.sum_comp e.val (fun i => ((1 : ℕ) : ℝ) * y.val i ^ 2)
  refine ⟨⟨R,hn⟩, fun v => ?_⟩
  obtain ⟨y,rfl⟩ := u.surjective v
  change (datumSingletonChart d hb).planeParameter x (u (centrePerm hr e.val (u.symm (u y)))) = _
  rw [LinearEquiv.symm_apply_apply, datumSingletonChart_parameter, datumSingletonChart_parameter]
  funext i
  simp only [Function.comp_apply, datumCentrePoint, hx e]
  rfl

variable {D} {x : D.Centre}

private theorem HasOrbitIsometries.integrable_comp (h : D.HasOrbitIsometries x L s)
    {f : Z → ℂ} (hi : Integrable (fun v => f (D.planeParameter x v))) (e : datumStabilizer L s) :
    Integrable (fun v => f (D.planeParameter x v ∘ e.val)) := by
  obtain ⟨R,hR⟩ := h e
  simp_rw [← hR]
  exact (R.measurePreserving.integrable_comp_emb
    R.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding).mpr hi

theorem HasOrbitIsometries.integrable_sum (h : D.HasOrbitIsometries x L s)
    {f : Z → ℂ} (hi : Integrable (fun v => f (D.planeParameter x v))) :
    Integrable (fun v => datumOrbitSum L s f (D.planeParameter x v)) :=
  integrable_finsetSum _ fun e _ => h.integrable_comp hi e

theorem HasOrbitIsometries.integral_probe (h : D.HasOrbitIsometries x L s)
    (K : ℝ) (p : ℕ) (a : ℝ × ℕ) {τ : W} (hτ : reflectedHeight s ∘ τ = s) (f : Z → ℂ)
    (hi : Integrable (fun v => f (D.planeParameter x v) * pairedProbe s K p a τ (D.planeParameter x v))) :
    (∫ v, datumOrbitSum L s f (D.planeParameter x v) * pairedProbe s K p a τ (D.planeParameter x v)) =
      (Fintype.card (datumStabilizer L s) : ℂ) *
        ∫ v, f (D.planeParameter x v) * pairedProbe s K p a τ (D.planeParameter x v) := by
  let g := fun z : Z => f z * pairedProbe s K p a τ z
  have he (z : Z) : datumOrbitSum L s f z * pairedProbe s K p a τ z = datumOrbitSum L s g z := by
    simp only [datumOrbitSum, Finset.sum_mul, g, pairedProbe_comp K p a hτ]
  simp_rw [he, datumOrbitSum]
  rw [integral_finsetSum _ (fun e _ => h.integrable_comp (f := g) hi e)]
  have he' (e : datumStabilizer L s) : (∫ v, g (D.planeParameter x v ∘ e.val)) =
      ∫ v, g (D.planeParameter x v) := by
    obtain ⟨R,hR⟩ := h e
    simp_rw [← hR]
    exact R.measurePreserving.integral_comp R.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
      (fun v => g (D.planeParameter x v))
  simp only [he', Finset.sum_const, Finset.card_univ, nsmul_eq_mul, g]

theorem HasScaledPlaneGrowth.orbit {y : ℝ → D.Centre} {f : Z → ℂ} {q N : ℕ}
    (hg : D.HasScaledPlaneGrowth y (fun T v => f (D.planeParameter (y T) v)) q N)
    (h : ∀ T : ℝ, 1 ≤ T → D.HasOrbitIsometries (y T) L s) :
    D.HasScaledPlaneGrowth y (fun T v => datumOrbitSum L s f (D.planeParameter (y T) v)) q N := by
  obtain ⟨A,ha,hA⟩ := hg
  refine ⟨Fintype.card (datumStabilizer L s) * A, by positivity, fun T ht v => ?_⟩
  let z := D.planeParameter (y T) v
  refine (norm_sum_le _ _).trans ?_
  rw [mul_assoc _ A, mul_assoc, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun e _ => ?_
  obtain ⟨R,hR⟩ := h T ht e
  have hle : ‖z ∘ e.val‖ ≤ ‖z‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm z (e.val i)
  have hh := hA T ht (R v)
  dsimp only at hh
  rw [hR] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (add_le_add_right hle 1) N) (by positivity))

end HeightIntervalChart
end Langlands.Global.GeneralLinearResidual
