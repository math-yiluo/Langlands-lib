import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallPolarization
import Langlands.Representation.Archimedean.UnitaryFinitePolynomial

/-! # Separating tests on the compact complex root group -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.ComplexKernel

open _root_.MeasureTheory Langlands.Archimedean.UnitaryFinitePolynomial
open scoped Matrix ComplexConjugate

abbrev SU := Matrix.specialUnitaryGroup (Fin 2) ℂ

scoped instance : CompactSpace SU := by
  apply isCompact_iff_compactSpace.mp
  have h : IsClosed {m : Matrix (Fin 2) (Fin 2) ℂ | m.det = 1} :=
    isClosed_eq continuous_id.matrix_det continuous_const
  exact (isCompact_unitary 2).inter_right h

scoped instance : IsTopologicalGroup SU where
  continuous_mul := continuous_mul
  continuous_inv := by
    refine continuous_induced_rng.mpr ?_
    exact continuous_subtype_val.star

scoped instance : MeasurableSpace SU := borel _
scoped instance : BorelSpace SU := ⟨rfl⟩

/-- Evaluation of a row on a column vector, as a continuous function on the compact group. -/
def row (i : Fin 2) : (Fin 2 → ℂ) →ₗ[ℂ] C(SU, ℂ) where
  toFun v := ⟨fun k => k.val i 0 * v 0 + k.val i 1 * v 1,
    ((continuous_subtype_val.matrix_elem i 0).mul continuous_const).add
      ((continuous_subtype_val.matrix_elem i 1).mul continuous_const)⟩
  map_add' x y := by ext k; simp; ring
  map_smul' c x := by ext k; simp; ring

theorem row_apply (i : Fin 2) (v : Fin 2 → ℂ) (k : SU) :
    row i v k = k.val i 0 * v 0 + k.val i 1 * v 1 := rfl

/-- A polarized matrix coefficient of bidegree `(p,q)`. -/
def power (v : Fin 2 → ℂ) (p q : ℕ) : C(SU, ℂ) := row 0 v ^ p * row 1 v ^ q

theorem power_apply (v : Fin 2 → ℂ) (p q : ℕ) (k : SU) :
    power v p q k = row 0 v k ^ p * row 1 v k ^ q := rfl

private theorem minors (v w : Fin 2 → ℂ) : ∃ c : ℂ,
    row 0 v * row 1 w - row 0 w * row 1 v = algebraMap ℂ C(SU, ℂ) c := by
  refine ⟨v 0 * w 1 - v 1 * w 0, ?_⟩
  ext k
  have h : k.val.det = 1 := k.property.2
  rw [Matrix.det_fin_two] at h
  simp only [ContinuousMap.sub_apply, ContinuousMap.mul_apply, row_apply]
  change _ = v 0 * w 1 - v 1 * w 0
  linear_combination (v 0 * w 1 - v 1 * w 0) * h

theorem star_entries (k : SU) : conj (k.val 0 0) = k.val 1 1 ∧ conj (k.val 0 1) = -k.val 1 0 := by
  have h : star k.val = k.val.adjugate := by
    have hl : star k.val * k.val = 1 := k.property.1.1
    have hr : k.val * k.val.adjugate = 1 := by
      rw [Matrix.mul_adjugate, show k.val.det = 1 from k.property.2, one_smul]
    exact left_inv_eq_right_inv hl hr
  rw [Matrix.star_eq_conjTranspose, Matrix.adjugate_fin_two] at h
  exact ⟨congrArg (fun m => m 0 0) h, congrArg (fun m => m 1 0) h⟩

private theorem star_row (v : Fin 2 → ℂ) :
    star (row 0 v) = row 1 ![-conj (v 1), conj (v 0)] := by
  ext k
  simp [row_apply, (star_entries k).1, (star_entries k).2]
  ring

private def functions := StarAlgebra.adjoin ℂ (Set.range (row 0))

private theorem functions_le : functions.toSubalgebra.toSubmodule ≤ polarized (row 0) (row 1) := by
  refine le_trans ?_ (adjoin_le_polarized (row 0) (row 1) minors)
  change functions.toSubalgebra ≤ Algebra.adjoin ℂ (Set.range (row 0) ∪ Set.range (row 1))
  rw [functions, StarAlgebra.adjoin_toSubalgebra]
  apply Algebra.adjoin_mono
  apply Set.union_subset_union_right
  intro φ h
  rw [Set.mem_star] at h
  obtain ⟨v,hv⟩ := h
  exact ⟨_, (star_row v).symm.trans (by rw [hv, star_star])⟩

private theorem separates : functions.SeparatesPoints := by
  intro k l h
  have hne : ∃ j, k.val 0 j ≠ l.val 0 j := by
    by_contra! he
    apply h
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j
    · exact he _
    · exact he _
    · change k.val 1 0 = l.val 1 0
      exact neg_injective (by rw [← (star_entries k).2, ← (star_entries l).2, he])
    · change k.val 1 1 = l.val 1 1
      rw [← (star_entries k).1, ← (star_entries l).1, he]
  obtain ⟨j,hj⟩ := hne
  let v : Fin 2 → ℂ := Pi.single j 1
  refine ⟨row 0 v, ⟨_, StarAlgebra.subset_adjoin ℂ _ ⟨v,rfl⟩, rfl⟩, ?_⟩
  fin_cases j <;> simpa [row_apply, v, Pi.single_apply] using hj

/-- The polarized powers span a uniformly dense subspace. -/
theorem dense_polarized : Dense (polarized (row 0) (row 1) : Set C(SU, ℂ)) := by
  intro f
  have h : f ∈ functions.topologicalClosure := by
    rw [ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints functions separates]
    exact StarSubalgebra.mem_top
  rw [← SetLike.mem_coe, StarSubalgebra.topologicalClosure_coe] at h
  exact closure_mono (show (functions : Set C(SU, ℂ)) ⊆ _ from fun _ hx => functions_le hx) h

variable (μ : Measure SU) [μ.IsHaarMeasure]

theorem compact_integrable {E : Type*} [NormedAddCommGroup E] {f : SU → E}
    (hf : Continuous f) : Integrable f μ :=
  integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

/-- Bilinear Haar pairing against a continuous test function. -/
def pairing (g : C(SU, ℂ)) : C(SU, ℂ) →L[ℂ] ℂ where
  toFun f := ∫ k, g k * f k ∂μ
  map_add' f h := by
    simp only [ContinuousMap.add_apply, mul_add]
    exact integral_add (compact_integrable μ (g.continuous.mul f.continuous))
      (compact_integrable μ (g.continuous.mul h.continuous))
  map_smul' c f := by
    simp only [ContinuousMap.smul_apply, RingHom.id_apply, smul_eq_mul, mul_left_comm _ c]
    exact integral_const_mul c _
  cont := by
    have h : (fun f : C(SU, ℂ) => ∫ k, g k * f k ∂μ) =
        (fun F : Lp ℂ 1 μ => ∫ k, F k ∂μ) ∘ ContinuousMap.toLp (E := ℂ) 1 μ ℂ ∘
          (fun f => g * f) := by
      funext f
      exact (integral_congr_ae (ContinuousMap.coeFn_toLp (E := ℂ) (p := 1) (𝕜 := ℂ) μ
        (g * f))).symm
    rw [h]
    exact continuous_integral.comp ((ContinuousMap.toLp (E := ℂ) 1 μ ℂ).continuous.comp
      (continuous_const.mul continuous_id))

theorem pairing_apply (g f : C(SU, ℂ)) : pairing μ g f = ∫ k, g k * f k ∂μ := rfl

theorem eq_zero_of_power (g : C(SU, ℂ))
    (h : ∀ v p q, pairing μ (power v p q) g = 0) : g = 0 := by
  have hs : polarized (row 0) (row 1) ≤ LinearMap.ker (pairing μ g).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,p,q,rfl⟩
    change pairing μ g (power v p q) = 0
    simpa only [pairing_apply, mul_comm] using h v p q
  have hclosed : IsClosed {f | pairing μ g f = 0} :=
    isClosed_eq (pairing μ g).continuous continuous_const
  have he : pairing μ g (star g) = 0 :=
    closure_minimal (fun _ hx => hs hx) hclosed (dense_polarized (star g))
  simp only [pairing_apply, ContinuousMap.star_apply, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, integral_complex_ofReal, Complex.ofReal_eq_zero] at he
  have hc := g.continuous.norm.pow 2
  have hae := (integral_eq_zero_iff_of_nonneg (fun k => sq_nonneg _) (compact_integrable μ hc)).mp he
  have heq := (Continuous.ae_eq_iff_eq μ hc continuous_const).mp hae
  ext k
  have hx : ‖g k‖ ^ 2 = 0 := congrFun heq k
  simpa using hx

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.ComplexKernel
