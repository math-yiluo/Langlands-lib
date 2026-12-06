import Langlands.Representation.Archimedean.RankOneMatrixCoefficient
import Langlands.Representation.Archimedean.UnitaryFinitePolynomial
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Matrix coefficient tests on the middle compact group -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean.RankOneMatrixCoefficient

open MeasureTheory UnitaryFinitePolynomial
open scoped ComplexConjugate Matrix TensorProduct

variable {r : ℕ}

local notation "M" => Matrix.unitaryGroup (Fin r) ℂ
local notation "Mid" => Matrix (Fin r) (Fin r) ℂ

theorem continuous_unitaryToUnits : Continuous (Unitary.toUnits : M → Midˣ) := by
  apply Units.continuous_iff.mpr
  exact ⟨continuous_subtype_val, continuous_star.comp continuous_subtype_val⟩

/-- The middle compact representation of a rank-one coefficient model. -/
def middleCompact (A : Model r) : Representation ℂ M A.middle.Space :=
  A.middle.group.comp Unitary.toUnits

theorem continuous_middleCompact_coeff (A : Model r) (v : A.middle.Space) (ℓ : A.middle.Space →ₗ[ℂ] ℂ) :
    Continuous fun m => ℓ (middleCompact A m v) :=
  (A.middle.continuous_coeff v ℓ).comp continuous_unitaryToUnits

/-- A coefficient of a middle compact representation pulled back by inversion. -/
def testFunction (A : Model r) (v : A.middle.Space) (ℓ : A.middle.Space →ₗ[ℂ] ℂ) : C(M, ℂ) :=
  ⟨fun m => ℓ (middleCompact A m⁻¹ v), (continuous_middleCompact_coeff A v ℓ).comp continuous_inv⟩

theorem testFunction_apply (A : Model r) (v : A.middle.Space) (ℓ : A.middle.Space →ₗ[ℂ] ℂ) (m : M) :
    testFunction A v ℓ m = ℓ (middleCompact A m⁻¹ v) := rfl

variable (r) in
private def testCoefficients : Set C(M, ℂ) :=
  {f | ∃ (A : Model r) (v : A.middle.Space) (ℓ : A.middle.Space →ₗ[ℂ] ℂ),
    testFunction A v ℓ = f}

private theorem one_mem_testCoefficients : (1 : C(M, ℂ)) ∈ testCoefficients r := by
  refine ⟨trivial r, (1 : ℂ), LinearMap.id, ?_⟩
  apply ContinuousMap.ext
  intro m
  rfl

private theorem mul_mem_testCoefficients {f g : C(M, ℂ)}
    (hf : f ∈ testCoefficients r) (hg : g ∈ testCoefficients r) : f * g ∈ testCoefficients r := by
  obtain ⟨A, v, ℓ, rfl⟩ := hf
  obtain ⟨B, w, η, rfl⟩ := hg
  let F : A.middle.Space ⊗[ℂ] B.middle.Space →ₗ[ℂ] ℂ :=
    (TensorProduct.lid ℂ ℂ).toLinearMap.comp (TensorProduct.map ℓ η)
  refine ⟨tensor r A B, v ⊗ₜ[ℂ] w, F, ?_⟩
  apply ContinuousMap.ext
  intro m
  change F ((A.middle.tensor B.middle).group (Unitary.toUnits m⁻¹) (v ⊗ₜ[ℂ] w)) = _
  rw [FiniteMatrixRepresentation.tensor_group_tmul]
  simp only [F, LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
    TensorProduct.lid_tmul, smul_eq_mul, ContinuousMap.mul_apply, testFunction_apply]
  rfl

private theorem coord_mem_testCoefficients (x : (Fin r × Fin r) ⊕ (Fin r × Fin r)) :
    coord r x ∈ testCoefficients r := by
  cases x with
  | inl ij =>
    obtain ⟨i, j⟩ := ij
    refine ⟨contragredient r, (Pi.single i (1 : ℂ) : Fin r → ℂ), LinearMap.proj j, ?_⟩
    apply ContinuousMap.ext
    intro m
    change (↑((Unitary.toUnits m⁻¹)⁻¹) : Mid)ᵀ.mulVec (Pi.single i (1 : ℂ) : Fin r → ℂ) j = _
    rw [← map_inv, inv_inv, Matrix.mulVec_single_one]
    rfl
  | inr ij =>
    obtain ⟨i, j⟩ := ij
    refine ⟨natural r, (Pi.single i (1 : ℂ) : Fin r → ℂ), LinearMap.proj j, ?_⟩
    apply ContinuousMap.ext
    intro m
    change ((m⁻¹ : M) : Mid).mulVec (Pi.single i (1 : ℂ) : Fin r → ℂ) j = _
    rw [Matrix.mulVec_single_one, Matrix.UnitaryGroup.inv_val]
    rfl

variable (r) in
/-- The algebra spanned by the middle compact coefficients of the
finite-dimensional rank-one coefficient models. -/
def middleCompactTestAlgebra : Subalgebra ℂ C(M, ℂ) where
  carrier := Submodule.span ℂ (testCoefficients r)
  zero_mem' := Submodule.zero_mem _
  add_mem' := Submodule.add_mem _
  one_mem' := Submodule.subset_span one_mem_testCoefficients
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c (Submodule.subset_span one_mem_testCoefficients)
  mul_mem' {f g} hf hg := by
    have hle : Submodule.span ℂ (testCoefficients r) * Submodule.span ℂ (testCoefficients r) ≤
        Submodule.span ℂ (testCoefficients r) := by
      rw [Submodule.span_mul_span]
      apply Submodule.span_le.mpr
      rintro _ ⟨x, hx, y, hy, rfl⟩
      exact Submodule.subset_span (mul_mem_testCoefficients hx hy)
    exact hle (Submodule.mul_mem_mul hf hg)

theorem polynomialStar_le_middleCompactTestAlgebra :
    (polynomialStar r).toSubalgebra ≤ middleCompactTestAlgebra r := by
  rw [polynomialStar_toSubalgebra]
  apply Algebra.adjoin_le (R := ℂ)
  rintro _ ⟨x, rfl⟩
  exact Submodule.subset_span (coord_mem_testCoefficients x)

/-- A nonzero continuous function pairs nontrivially with at least one
middle compact coefficient of a finite-dimensional rank-one model. -/
theorem exists_nonzero_middleCompact_integral (μ : Measure M) [μ.IsHaarMeasure]
    (g : C(M, ℂ)) (hg : g ≠ 0) :
    ∃ (A : Model r) (v : A.middle.Space) (ℓ : A.middle.Space →ₗ[ℂ] ℂ),
      ∫ m, testFunction A v ℓ m * g m ∂μ ≠ 0 := by
  by_contra! h
  apply hg
  apply eq_zero_of_integral_polynomial_mul_eq_zero μ g
  let F : C(M, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ m, f m * g m ∂μ
      map_add' := fun f f' => by
        simp only [ContinuousMap.add_apply, add_mul]
        exact integral_add (integrable_of_continuous μ (f.continuous.mul g.continuous))
          (integrable_of_continuous μ (f'.continuous.mul g.continuous))
      map_smul' := fun c f => by
        simp only [ContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
        exact integral_const_mul c _ }
  have hspan : Submodule.span ℂ (testCoefficients r) ≤ F.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨A, v, ℓ, rfl⟩
    exact LinearMap.mem_ker.mpr (h A v ℓ)
  intro f hf
  exact hspan (polynomialStar_le_middleCompactTestAlgebra hf)

end Langlands.Archimedean.RankOneMatrixCoefficient
