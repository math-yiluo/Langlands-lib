import Langlands.MeasureTheory.Group.OrbitIntegralComparison
import Langlands.Representation.Archimedean.ComplexLastRowIntegral
import Langlands.Shimura.Unitary.HarrisBoundarySphereMoment

/-! # Compact Haar measure and polar measure on the Harris boundary -/

set_option autoImplicit false
set_option quotPrecheck false

noncomputable section

namespace Langlands.Shimura

open Matrix MeasureTheory MeasureTheory.Measure Metric Set WithLp
open Langlands.Archimedean Langlands.Archimedean.ComplexLastRowIntegral
open Langlands.Archimedean.ComplexDuality
open scoped ENNReal Pointwise
open scoped Langlands.Archimedean.ComplexDuality

variable {m : ℕ}

local notation "n" => m + 1
local notation "E" => EuclideanSpace ℂ (Fin n)
local notation "S" => sphere (0 : E) 1
local notation "U" => unitaryCompact ℂ n
local notation "μS" => harrisBoundarySphereMeasure n

private def boundaryMatrix (k : U) : Matrix (Fin n) (Fin n) ℂ :=
  ((k : Langlands.GeneralLinear n ℂ) : Matrix (Fin n) (Fin n) ℂ)

private def boundaryRowIsometry (k : U) : E ≃ₗᵢ[ℝ] E := by
  let A := boundaryMatrix k
  have hA : A * Aᴴ = 1 := mul_conjTranspose_eq_one k
  have hA' : Aᴴ * A = 1 := mul_eq_one_comm.mp hA
  let L : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun x => x ᵥ* A
      invFun := fun x => x ᵥ* Aᴴ
      left_inv := fun x => by simp [vecMul_vecMul, hA]
      right_inv := fun x => by simp [vecMul_vecMul, hA']
      map_add' := fun x y => add_vecMul A x y
      map_smul' := fun c x => smul_vecMul c x A }
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℂ)).toLinearEquiv
  refine ⟨e.trans ((L.restrictScalars ℝ).trans e.symm), fun v => ?_⟩
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  exact sqNorm_vecMul hA v.ofLp

/-- Right multiplication by a unitary matrix on boundary row vectors. -/
def harrisBoundaryRotate (k : U) : S ≃ₜ S where
  toFun v := ⟨boundaryRowIsometry k v.val,
    mem_sphere_zero_iff_norm.mpr ((boundaryRowIsometry k).norm_map v.val |>.trans
      (mem_sphere_zero_iff_norm.mp v.property))⟩
  invFun v := ⟨(boundaryRowIsometry k).symm v.val,
    mem_sphere_zero_iff_norm.mpr ((boundaryRowIsometry k).symm.norm_map v.val |>.trans
      (mem_sphere_zero_iff_norm.mp v.property))⟩
  left_inv v := Subtype.ext ((boundaryRowIsometry k).symm_apply_apply v.val)
  right_inv v := Subtype.ext ((boundaryRowIsometry k).apply_symm_apply v.val)
  continuous_toFun := ((boundaryRowIsometry k).continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((boundaryRowIsometry k).symm.continuous.comp continuous_subtype_val).subtype_mk _

theorem harrisBoundaryRotate_val (k : U) (v : S) :
    (harrisBoundaryRotate k v).val = toLp 2 (v.val.ofLp ᵥ* boundaryMatrix k) := rfl

private theorem measurePreserving_isometry_addHaar (L : E ≃ₗᵢ[ℝ] E)
    (η : Measure E) [η.IsAddHaarMeasure] : MeasurePreserving L η η := by
  let Q : TopologicalSpace.PositiveCompacts E :=
    ⟨⟨closedBall 0 1, isCompact_closedBall _ _⟩, by
      rw [interior_closedBall' (0 : E) 1]
      exact ⟨0, by simp⟩⟩
  let θ : Measure E := Measure.map L.toContinuousLinearEquiv η
  let : θ.IsAddHaarMeasure := L.toContinuousLinearEquiv.isAddHaarMeasure_map η
  have hQ : θ Q = η Q := by
    change (Measure.map L η) (closedBall 0 1) = η (closedBall 0 1)
    rw [Measure.map_apply L.continuous.measurable isClosed_closedBall.measurableSet]
    congr 1
    ext v
    simp [Metric.mem_closedBall, dist_zero_right]
  refine ⟨L.continuous.measurable, ?_⟩
  change θ = η
  exact (addHaarMeasure_unique θ Q).trans
    (hQ ▸ (addHaarMeasure_unique η Q).symm)

private theorem measurableSet_boundarySector {t : Set S} (ht : MeasurableSet t) :
    MeasurableSet (Ioo (0 : ℝ) 1 • (Subtype.val '' t : Set E)) := by
  let H := homeomorphUnitSphereProd E
  let f : S × Ioi (0 : ℝ) → E := Subtype.val ∘ H.symm
  have hf : MeasurableEmbedding f :=
    (MeasurableEmbedding.subtype_coe (measurableSet_singleton (0 : E)).compl).comp
      H.symm.measurableEmbedding
  let T : Set (S × Ioi (0 : ℝ)) := t ×ˢ Iio ⟨1, mem_Ioi.mpr one_pos⟩
  have he : f '' T = Ioo (0 : ℝ) 1 • (Subtype.val '' t : Set E) := by
    ext x
    constructor
    · rintro ⟨⟨v, a⟩, h, rfl⟩
      change Subtype.val ((homeomorphUnitSphereProd E).symm (v, a)) ∈ _
      rw [homeomorphUnitSphereProd_symm_apply_coe]
      exact ⟨a.val, ⟨a.property, h.2⟩, v.val, ⟨v, h.1, rfl⟩, rfl⟩
    · rintro ⟨a, ha, _, ⟨v, hv, rfl⟩, rfl⟩
      refine ⟨(v, ⟨a, ha.1⟩), ⟨hv, ha.2⟩, ?_⟩
      change Subtype.val ((homeomorphUnitSphereProd E).symm (v, ⟨a, ha.1⟩)) = a • v.val
      rw [homeomorphUnitSphereProd_symm_apply_coe]
  exact he ▸ hf.measurableSet_image.mpr (ht.prod measurableSet_Iio)

/-- The polar sphere measure is invariant under the unitary rotations. -/
theorem measurePreserving_harrisBoundaryRotate (k : U) :
    MeasurePreserving (harrisBoundaryRotate k) μS μS := by
  let e : (Fin n → ℂ) ≃L[ℝ] E :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℂ)).symm
  let η : Measure E := Measure.map e volume
  let : η.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  let L := boundaryRowIsometry k
  let R := harrisBoundaryRotate k
  change MeasurePreserving R η.toSphere η.toSphere
  refine ⟨R.continuous.measurable, Measure.ext fun t ht => ?_⟩
  rw [Measure.map_apply R.continuous.measurable ht, η.toSphere_apply' (R.continuous.measurable ht),
    η.toSphere_apply' ht]
  let T := Ioo (0 : ℝ) 1 • (Subtype.val '' t : Set E)
  have he : Ioo (0 : ℝ) 1 • (Subtype.val '' (R ⁻¹' t) : Set E) = L ⁻¹' T := by
    ext x
    constructor
    · rintro ⟨a, ha, _, ⟨v, hv, rfl⟩, rfl⟩
      change L (a • v.val) ∈ T
      rw [L.map_smul]
      exact ⟨a, ha, (R v).val, ⟨R v, hv, rfl⟩, rfl⟩
    · rintro hx
      change L x ∈ T at hx
      obtain ⟨a, ha, _, ⟨v, hv, rfl⟩, h⟩ := hx
      refine ⟨a, ha, (R.symm v).val, ⟨R.symm v, ?_, rfl⟩, ?_⟩
      · change R (R.symm v) ∈ t
        rwa [R.apply_symm_apply]
      · change a • L.symm v.val = x
        change a • v.val = L x at h
        rw [← L.symm.map_smul, h, L.symm_apply_apply]
  rw [he, ← Measure.map_apply L.continuous.measurable (measurableSet_boundarySector ht),
    (measurePreserving_isometry_addHaar L η).map_eq]

private def boundaryLastUnit : S :=
  ⟨toLp 2 (Pi.single (Fin.last m) 1), by
    apply mem_sphere_zero_iff_norm.mpr
    simp⟩

/-- The last row of a unitary matrix, viewed on the complex unit sphere. -/
def harrisBoundaryLastRow (k : U) : S := harrisBoundaryRotate k boundaryLastUnit

theorem harrisBoundaryLastRow_val (k : U) :
    (harrisBoundaryLastRow k).val = toLp 2 (lastRow k) := by
  change toLp 2 (Pi.single (Fin.last m) 1 ᵥ* boundaryMatrix k) = _
  congr 1
  funext i
  simp [vecMul, dotProduct, lastRow, boundaryMatrix, Pi.single_apply]

private theorem surjective_harrisBoundaryLastRow : Function.Surjective (harrisBoundaryLastRow (m := m)) := by
  intro v
  have hv : sqNorm v.val.ofLp = 1 := by
    rw [sqNorm, ← EuclideanSpace.norm_sq_eq, mem_sphere_zero_iff_norm.mp v.property, one_pow]
  obtain ⟨A, hA, hrow⟩ := exists_unitary_lastRow v.val.ofLp hv
  have hmem : A ∈ Matrix.unitaryGroup (Fin n) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    exact hA
  let k : U := ⟨Unitary.toUnits ⟨A, hmem⟩, hmem⟩
  refine ⟨k, Subtype.ext ?_⟩
  rw [harrisBoundaryLastRow_val]
  exact congrArg (toLp 2) hrow

/-- Haar probability on the unitary group pushes forward under the last-row
map to the polar sphere measure divided by its mass. -/
theorem lintegral_harrisBoundaryLastRow_eq {f : S → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ k : U, f (harrisBoundaryLastRow k) ∂unitaryHaar n) =
      (μS univ)⁻¹ * (∫⁻ v, f v ∂μS) := by
  let act (k : U) (v : S) := harrisBoundaryRotate k⁻¹ v
  have hact : Measurable (fun x : U × S => act x.1 x.2) := by
    have h : Measurable (fun x : U × S => x.2.val.ofLp ᵥ* boundaryMatrix x.1⁻¹) :=
      measurable_vecMul_unitary.comp (measurable_inv.comp measurable_fst |>.prodMk
        ((PiLp.continuous_ofLp 2 _).measurable.comp
          (continuous_subtype_val.measurable.comp measurable_snd)))
    exact ((PiLp.continuous_toLp 2 _).measurable.comp h).subtype_mk
  have hmul (g h : U) (v : S) : act g (act h v) = act (g * h) v := by
    apply Subtype.ext
    simp only [act, harrisBoundaryRotate_val, ofLp_toLp, vecMul_vecMul, _root_.mul_inv_rev]
    rfl
  have hinv (g : U) : ∀ᵐ v ∂μS, act g⁻¹ (act g v) = v :=
    Filter.Eventually.of_forall fun v => by
      rw [hmul, inv_mul_cancel]
      apply Subtype.ext
      simp [act, harrisBoundaryRotate_val, boundaryMatrix]
  have htrans (v : S) : ∃ k : U, act k boundaryLastUnit = v := by
    obtain ⟨k, hk⟩ := surjective_harrisBoundaryLastRow v
    exact ⟨k⁻¹, by simpa [act, harrisBoundaryLastRow] using hk⟩
  let e : (Fin n → ℂ) ≃L[ℝ] E :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℂ)).symm
  let η : Measure E := Measure.map e volume
  let : η.IsAddHaarMeasure := e.isAddHaarMeasure_map volume
  have hmass : μS univ ≠ 0 := by
    change η.toSphere univ ≠ 0
    exact fun h => η.toSphere_ne_zero (measure_univ_eq_zero.mp h)
  let σ : S → U := fun v => Classical.choose (htrans v)
  have hσ : ∀ᵐ v ∂μS, act (σ v) boundaryLastUnit = v :=
    Filter.Eventually.of_forall fun v => Classical.choose_spec (htrans v)
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  let : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ)ᵐᵒᵖ :=
    (MulOpposite.opHomeomorph (M := Matrix (Fin n) (Fin n) ℂ)).symm.secondCountableTopology
  let : SecondCountableTopology (Langlands.GeneralLinear n ℂ) :=
    Units.isEmbedding_embedProduct.secondCountableTopology
  let : SecondCountableTopology U := TopologicalSpace.Subtype.secondCountableTopology _
  let : MeasurableMul₂ U := ⟨continuous_mul.measurable⟩
  simpa [act, harrisBoundaryLastRow] using
    Langlands.lintegral_orbit_inv_eq (μ := unitaryHaar n) (ν := μS) act hact
      (fun g => measurePreserving_harrisBoundaryRotate g⁻¹) hinv boundaryLastUnit σ hσ
      (fun g h => hmul g h boundaryLastUnit) MeasurableSet.univ hmass (measure_lt_top μS univ).ne hf

end Langlands.Shimura
