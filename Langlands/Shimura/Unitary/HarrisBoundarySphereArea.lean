import Langlands.Shimura.Unitary.HarrisBoundarySphereCap
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-!
# Area of the complex unit sphere

Product Lebesgue measure on the complex coordinates becomes Euclidean
volume in the real orthonormal basis given by `1` and `I` in each
coordinate. The polar sphere measure then has the usual area.
-/

open MeasureTheory Metric Set
open scoped BigOperators Nat

namespace Langlands.Shimura

noncomputable section

set_option autoImplicit false

/-- The real orthonormal basis given by `1` and `I` in each coordinate. -/
def complexEuclideanRealBasis (ι : Type*) [Fintype ι] :
    OrthonormalBasis (Σ _ : ι, Fin 2) ℝ (EuclideanSpace ℂ ι) :=
  Pi.orthonormalBasis (fun _ => Complex.orthonormalBasisOneI)

private theorem measurePreserving_uncurryRealCoordinates (ι : Type*) [Fintype ι] :
    MeasurePreserving (MeasurableEquiv.piCurry (fun (_ : ι) (_ : Fin 2) => ℝ)).symm := by
  let e := (MeasurableEquiv.piCurry (fun (_ : ι) (_ : Fin 2) => ℝ)).symm
  refine ⟨e.measurable, ?_⟩
  apply (Measure.pi_eq (μ := fun _ : Σ _ : ι, Fin 2 => (volume : Measure ℝ)) ?_).symm
  intro s hs
  have hpre : e ⁻¹' (univ.pi s) = univ.pi (fun i : ι => univ.pi (fun j : Fin 2 => s ⟨i, j⟩)) := by
    ext x
    simp only [mem_preimage, mem_univ_pi, e, MeasurableEquiv.coe_piCurry_symm, Sigma.uncurry]
    exact ⟨fun h i j => h ⟨i, j⟩, fun h a => h a.1 a.2⟩
  rw [MeasurableEquiv.map_apply, hpre, volume_pi_pi]
  simp only [volume_pi_pi]
  exact (Fintype.prod_sigma (fun a => volume (s a))).symm

/-- The coordinate map from a product of complex planes preserves volume
when the target is equipped with its real Euclidean structure. -/
theorem measurePreserving_toLp_complex (ι : Type*) [Fintype ι] :
    MeasurePreserving (@WithLp.toLp 2 (ι → ℂ)) := by
  let b := complexEuclideanRealBasis ι
  let e := (MeasurableEquiv.piCurry (fun (_ : ι) (_ : Fin 2) => ℝ)).symm
  let coordinates (x : ι → ℂ) (i : ι) := Complex.measurableEquivPi (x i)
  have hcoordinates : MeasurePreserving coordinates :=
    volume_preserving_pi (fun _ => Complex.volume_preserving_equiv_pi)
  have h := (PiLp.volume_preserving_toLp (Σ _ : ι, Fin 2)).comp
    ((measurePreserving_uncurryRealCoordinates ι).comp hcoordinates)
  have hrepr : (fun x : ι → ℂ => b.repr (WithLp.toLp 2 x)) =
      WithLp.toLp 2 ∘ e ∘ coordinates := by
    funext x
    ext a
    simp [b, complexEuclideanRealBasis, e, coordinates, Sigma.uncurry]
  have hmp : MeasurePreserving (fun x : ι → ℂ => b.repr (WithLp.toLp 2 x)) := by
    rw [hrepr]
    exact h
  convert b.measurePreserving_repr_symm.comp hmp using 1
  funext x
  exact (b.repr.symm_apply_apply _).symm

theorem harrisBoundarySphereMeasure_eq_volume_toSphere (m : ℕ) :
    harrisBoundarySphereMeasure m =
      (volume : Measure (EuclideanSpace ℂ (Fin m))).toSphere := by
  change (Measure.map (@WithLp.toLp 2 (Fin m → ℂ)) volume).toSphere = _
  rw [(measurePreserving_toLp_complex (Fin m)).map_eq]

/-- The unit sphere in `ℂ^(m+1)` has area `2 π^(m+1) / m!`. -/
theorem measureReal_harrisBoundarySphereMeasure_univ (m : ℕ) :
    (harrisBoundarySphereMeasure (m + 1)).real univ = 2 * Real.pi ^ (m + 1) / (m ! : ℝ) := by
  let E := EuclideanSpace ℂ (Fin (m + 1))
  have hd : Module.finrank ℝ E = 2 * (m + 1) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ E, Complex.finrank_real_complex, finrank_euclideanSpace_fin]
  rw [harrisBoundarySphereMeasure_eq_volume_toSphere, Measure.toSphere_real_apply_univ, hd,
    measureReal_def, InnerProductSpace.volume_ball_of_dim_even hd, ENNReal.ofReal_one, one_pow,
    one_mul, ENNReal.toReal_ofReal (by positivity), Nat.factorial_succ]
  push_cast
  field_simp

end

end Langlands.Shimura
