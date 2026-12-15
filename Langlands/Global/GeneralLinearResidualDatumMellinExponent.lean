import Langlands.Global.GeneralLinearResidualDatumPlaneSpectrum
import Langlands.Automorphic.OperatorDeterminantSliceGeometry
import Langlands.Analysis.HeightShiftCharacters

/-! # Mellin exponents in the original block order -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
open MeasureTheory NumberField
open scoped NNReal
namespace Langlands.Global.GeneralLinearResidual
open AdelicBlockParabolic AdelicBlockDeterminantCharacter
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation Langlands.Analysis

variable {F : Type} [Field F] [NumberField F] {n b m : ℕ} (d : Fin b → ℕ)
  (hd : ∑ i, (d i + 1) = n)
local notation "B" => cuspidalDatumShape d hd
local notation "V" => EuclideanSpace ℝ (Fin m)

/-- The diagonal blocks of the parabolic already realize every height vector. -/
theorem surjective_cuspidalDatumHeight : Function.Surjective (cuspidalDatumHeight (F := F) d hd) := by
  intro y
  let u (i : Fin b) : ℝ≥0ˣ := Units.mk0 ⟨Real.exp (y i), (Real.exp_pos _).le⟩
    (by exact ne_of_gt (show 0 < (⟨Real.exp (y i), (Real.exp_pos _).le⟩ : ℝ≥0) from Real.exp_pos _))
  choose a ha using fun i : Fin b => OperatorDeterminantSlice.exists_scalar_determinantNorm
    F (d i + 1) (Nat.succ_ne_zero _) (u i)
  let t : FullLevi F B := fun i => AdelicGL.scalar F (d i + 1) (a i)
  let p := (B).leviInParabolic (Adeles F) t
  refine ⟨p.val * 1, ?_⟩
  rw [cuspidalDatumHeight_of_mul d hd p 1 (one_mem _)]
  funext i
  unfold parabolicHeight p
  rw [(B).leviProjection_section]
  change Real.log ((determinantNorm F (d i + 1) (AdelicGL.scalar F (d i + 1) (a i)) : ℝ≥0) : ℝ) = y i
  rw [ha]
  exact Real.log_exp _

/-- In a Mellin chart of the projected heights, the centre projection lifts linearly. -/
theorem exists_datumHeightLift (F : Type) [Field F] [NumberField F]
    (Φ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] (Fin b → ℝ)) (hi : Function.Injective Φ)
    (h : ∀ g : AdelicGL F n, ∃ x, Φ x = cuspidalDatumCentreProjection d (cuspidalDatumHeight d hd g)) :
    ∃ H : (Fin b → ℝ) →ₗ[ℝ] V, Φ.comp H = datumCentreMap d := by
  obtain ⟨L, hL⟩ := Φ.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  refine ⟨L.comp (datumCentreMap d), ?_⟩
  apply LinearMap.ext
  intro y
  obtain ⟨g, rfl⟩ := surjective_cuspidalDatumHeight (F := F) d hd y
  obtain ⟨x, hx⟩ := h g
  change Φ (L (cuspidalDatumCentreProjection d _)) = cuspidalDatumCentreProjection d _
  rw [← hx, show L (Φ x) = x from DFunLike.congr_fun hL x]

variable (H : (Fin b → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin m))

/-- Pull a complex Mellin parameter back along the lift of projected block heights. -/
def datumMellinExponent (z : Fin m → ℂ) (i : Fin b) : ℂ :=
  ∑ j, z j * (H (Pi.single i 1) j : ℂ)

theorem sum_datumMellinExponent_mul (z : Fin m → ℂ) (y : Fin b → ℝ) :
    ∑ i, datumMellinExponent H z i * (y i : ℂ) = ∑ j, z j * (H y j : ℂ) := by
  have hy : H y = ∑ i, y i • H (Pi.single i 1) := by
    simp only [← map_smul, ← map_sum]
    congr 1
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hy]
  simp only [datumMellinExponent, Finset.sum_mul, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

include hd in
theorem datumMellinExponent_centred (hn : 0 < n)
    {Φ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] (Fin b → ℝ)} (hi : Function.Injective Φ)
    (hl : Φ.comp H = datumCentreMap d) (z : Fin m → ℂ) :
    ∑ i, datumMellinExponent H z i * (((d i + 1 : ℕ) : ℝ) : ℂ) = 0 := by
  let y (i : Fin b) : ℝ := ((d i + 1 : ℕ) : ℝ)
  have hs : ∑ i, y i = (n : ℝ) := by unfold y; exact_mod_cast hd
  have he : H y = 0 := by
    apply hi
    rw [← LinearMap.comp_apply, hl, map_zero]
    change y - ((∑ i, y i) / (∑ i, y i)) • y = 0
    rw [hs, div_self (by positivity), one_smul, sub_self]
  rw [sum_datumMellinExponent_mul H z y, he]
  simp

theorem compactHeightLaplace_datum_translate
    {Φ : EuclideanSpace ℝ (Fin m) →ₗ[ℝ] (Fin b → ℝ)} (hl : Φ.comp H = datumCentreMap d)
    (f : (Fin b → ℝ) → ℂ) (z : Fin m → ℂ) (y : Fin b → ℝ) :
    compactHeightLaplace (cuspidalDatumMellinProfile Φ (fun x => f (x - cuspidalDatumCentreProjection d y))) z =
      heightShiftCharacter y (datumMellinExponent H z) * compactHeightLaplace (cuspidalDatumMellinProfile Φ f) z := by
  change (∫ x, heightHeckePhase z x * f (Φ x - cuspidalDatumCentreProjection d y)) =
    heightShiftCharacter y (datumMellinExponent H z) * ∫ x, heightHeckePhase z x * f (Φ x)
  rw [← integral_sub_right_eq_self (fun x => heightHeckePhase z x * f (Φ x)) (H y), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hc : heightShiftCharacter y (datumMellinExponent H z) = heightHeckePhase z (H y) := by
    rw [heightShiftCharacter, sum_datumMellinExponent_mul]; rfl
  have hy : Φ (H y) = cuspidalDatumCentreProjection d y := DFunLike.congr_fun hl y
  dsimp only
  rw [hc, ← mul_assoc, ← heightHeckePhase_add, add_sub_cancel, map_sub, hy]

end Langlands.Global.GeneralLinearResidual
