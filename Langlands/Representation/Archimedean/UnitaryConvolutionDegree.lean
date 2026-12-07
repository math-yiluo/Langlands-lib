import Langlands.Representation.Archimedean.OrthogonalGroupAveraging
import Langlands.Representation.Archimedean.UnitaryFinitePolynomial
import Mathlib.RingTheory.Finiteness.Subalgebra

/-! # The polynomial degree filtration and convolution on the unitary group -/

noncomputable section

open MeasureTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean.UnitaryFinitePolynomial

local notation "U" n:max => Matrix.unitaryGroup (Fin n) ℂ

variable {n : ℕ}

/-- The span of the constant function and the entries and conjugate entries on `U(n)`. -/
def linearSpan (n : ℕ) : Submodule ℂ (U n → ℂ) :=
  1 ⊔ Submodule.span ℂ (Set.range fun a => (coord n a : U n → ℂ))

/-- Unitary polynomial functions of total degree at most `N`. -/
def degreeLE (n N : ℕ) : Submodule ℂ (U n → ℂ) :=
  linearSpan n ^ N

theorem one_le_linearSpan : (1 : Submodule ℂ (U n → ℂ)) ≤ linearSpan n :=
  le_sup_left

theorem coord_mem_linearSpan (a : (Fin n × Fin n) ⊕ (Fin n × Fin n)) :
    (coord n a : U n → ℂ) ∈ linearSpan n :=
  le_sup_right (a := (1 : Submodule ℂ (U n → ℂ)))
    (Submodule.subset_span ⟨a, rfl⟩)

theorem fg_linearSpan : (linearSpan n).FG :=
  Submodule.FG.sup ⟨{1}, by simp [Submodule.one_eq_span]⟩
    (Submodule.fg_span (Set.finite_range _))

instance finiteDimensional_degreeLE (N : ℕ) : FiniteDimensional ℂ (degreeLE n N) :=
  Module.Finite.iff_fg.mpr (fg_linearSpan.pow N)

theorem degreeLE_mono {N M : ℕ} (h : N ≤ M) : degreeLE n N ≤ degreeLE n M :=
  pow_le_pow_right' one_le_linearSpan h

theorem degreeLE_le_polynomialFunctions (N : ℕ) :
    degreeLE n N ≤ (polynomialFunctions n).toSubmodule := by
  have h₁ : (1 : Submodule ℂ (U n → ℂ)) ≤ (polynomialFunctions n).toSubmodule :=
    Submodule.one_le.mpr (Subalgebra.one_mem _)
  have hlin : linearSpan n ≤ (polynomialFunctions n).toSubmodule :=
    sup_le h₁ (Submodule.span_le.mpr fun _ h => Algebra.subset_adjoin h)
  rw [degreeLE]
  induction N with
  | zero => rwa [pow_zero]
  | succ N ih =>
    rw [pow_succ]
    exact Submodule.mul_le.mpr fun a ha b hb => (polynomialFunctions n).mul_mem (ih ha) (hlin hb)

theorem exists_mem_degreeLE {f : U n → ℂ} (hf : f ∈ polynomialFunctions n) :
    ∃ N, f ∈ degreeLE n N := by
  let S : Subalgebra ℂ (U n → ℂ) :=
    { carrier := {g | ∃ N, g ∈ degreeLE n N}
      mul_mem' := by
        rintro a b ⟨N, ha⟩ ⟨M, hb⟩
        refine ⟨N + M, ?_⟩
        rw [degreeLE, pow_add]
        exact Submodule.mul_mem_mul ha hb
      add_mem' := by
        rintro a b ⟨N, ha⟩ ⟨M, hb⟩
        exact ⟨max N M, add_mem (degreeLE_mono (le_max_left N M) ha)
          (degreeLE_mono (le_max_right N M) hb)⟩
      algebraMap_mem' := by
        intro c
        refine ⟨0, ?_⟩
        rw [degreeLE, pow_zero, Algebra.algebraMap_eq_smul_one]
        exact Submodule.smul_mem _ c (Submodule.one_le.mp le_rfl) }
  have hle : polynomialFunctions n ≤ S := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨a, rfl⟩
    exact ⟨1, by rw [degreeLE, pow_one]; exact coord_mem_linearSpan a⟩
  exact hle hf

private def precomp (a : U n → U n) : (U n → ℂ) →ₐ[ℂ] (U n → ℂ) :=
  AlgHom.pi fun x => Pi.evalAlgHom ℂ (fun _ : U n => ℂ) (a x)

private theorem precomp_mem_degreeLE (a : U n → U n)
    (ha : ∀ i, (fun x => coord n i (a x)) ∈ linearSpan n)
    {N : ℕ} {f : U n → ℂ} (hf : f ∈ degreeLE n N) :
    f ∘ a ∈ degreeLE n N := by
  have h : (linearSpan n).map (precomp a).toLinearMap ≤ linearSpan n := by
    rw [linearSpan, Submodule.map_sup, Submodule.map_one, Submodule.map_span]
    refine sup_le le_sup_left (Submodule.span_le.mpr ?_)
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ha i
  have hpow : (degreeLE n N).map (precomp a).toLinearMap ≤ degreeLE n N := by
    rw [degreeLE, Submodule.map_pow]
    exact pow_le_pow_left' h N
  exact hpow ⟨f, hf, rfl⟩

theorem right_mem_degreeLE {N : ℕ} {f : U n → ℂ} (hf : f ∈ degreeLE n N) (k : U n) :
    (fun x => f (x * k)) ∈ degreeLE n N := by
  apply precomp_mem_degreeLE (fun x => x * k) _ hf
  intro a
  rcases a with ij | ij
  · have h : (fun x => coord n (Sum.inl ij) (x * k)) =
        ∑ l : Fin n, k.val l ij.2 • (coord n (Sum.inl (ij.1, l)) : U n → ℂ) := by
      funext x
      simp only [coord_inl_apply, Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [h]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (coord_mem_linearSpan _)
  · have h : (fun x => coord n (Sum.inr ij) (x * k)) =
        ∑ l : Fin n, star (k.val l ij.2) • (coord n (Sum.inr (ij.1, l)) : U n → ℂ) := by
      funext x
      simp only [coord_inr_apply, Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, star_sum, star_mul', mul_comm]
    rw [h]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (coord_mem_linearSpan _)

theorem left_mem_degreeLE {N : ℕ} {f : U n → ℂ} (hf : f ∈ degreeLE n N) (k : U n) :
    (fun x => f (k * x)) ∈ degreeLE n N := by
  apply precomp_mem_degreeLE (fun x => k * x) _ hf
  intro a
  rcases a with ij | ij
  · have h : (fun x => coord n (Sum.inl ij) (k * x)) =
        ∑ l : Fin n, k.val ij.1 l • (coord n (Sum.inl (l, ij.2)) : U n → ℂ) := by
      funext x
      simp only [coord_inl_apply, Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
    rw [h]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (coord_mem_linearSpan _)
  · have h : (fun x => coord n (Sum.inr ij) (k * x)) =
        ∑ l : Fin n, star (k.val ij.1 l) • (coord n (Sum.inr (l, ij.2)) : U n → ℂ) := by
      funext x
      simp only [coord_inr_apply, Submonoid.coe_mul, Matrix.mul_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, star_sum, star_mul']
    rw [h]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (coord_mem_linearSpan _)

private local instance : SecondCountableTopology (U n) := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  exact TopologicalSpace.Subtype.secondCountableTopology (U n : Set (Matrix (Fin n) (Fin n) ℂ))

/-- The degree filtration in the space of continuous profiles with the supremum norm. -/
def continuousDegree (n N : ℕ) : Submodule ℂ C(U n, ℂ) :=
  (degreeLE n N).comap (ContinuousMap.coeFnLinearMap ℂ)

theorem mem_continuousDegree {N : ℕ} {f : C(U n, ℂ)} :
    f ∈ continuousDegree n N ↔ (f : U n → ℂ) ∈ degreeLE n N := Iff.rfl

instance (N : ℕ) : FiniteDimensional ℂ (continuousDegree n N) := by
  let L : continuousDegree n N →ₗ[ℂ] degreeLE n N :=
    ((ContinuousMap.coeFnLinearMap ℂ).comp (continuousDegree n N).subtype).codRestrict
      (degreeLE n N) (fun x => mem_continuousDegree.mp x.prop)
  apply Module.Finite.of_injective L
  intro f g h
  apply Subtype.ext
  apply ContinuousMap.coe_injective
  exact congrArg Subtype.val h

private def leftTranslation (k : U n) : C(U n, ℂ) →L[ℂ] C(U n, ℂ) :=
  ContinuousMap.compCLM ℂ ℂ ⟨fun x => k⁻¹ * x, continuous_const.mul continuous_id⟩

private theorem continuous_leftTranslation :
    Continuous (fun p : U n × C(U n, ℂ) => leftTranslation p.1 p.2) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (U n × C(U n, ℂ)) × U n => p.1.2 (p.1.1⁻¹ * p.2))
  have heval : Continuous (fun p : C(U n, ℂ) × U n => p.1 p.2) := continuous_eval
  exact heval.comp ((continuous_snd.comp continuous_fst).prodMk
    (((continuous_fst.comp continuous_fst).inv).mul continuous_snd))

section Measure

variable [MeasurableSpace (U n)] [BorelSpace (U n)]
  (μ : Measure (U n)) [IsFiniteMeasure μ]

/-- Left convolution on continuous unitary profiles. -/
def leftConvolution (w : C(U n, ℂ)) : C(U n, ℂ) →L[ℂ] C(U n, ℂ) :=
  compactAverage μ (continuous_leftTranslation (n := n)) w

set_option backward.isDefEq.respectTransparency true in
theorem leftConvolution_apply (w f : C(U n, ℂ)) (x : U n) :
    leftConvolution μ w f x = ∫ k, w k * f (k⁻¹ * x) ∂μ := by
  have hArg : Continuous (fun k : U n => (k, f)) := continuous_id.prodMk continuous_const
  have hTranslate := (continuous_leftTranslation (n := n)).comp hArg
  have hC : Continuous (fun k : U n => w k • leftTranslation k f) :=
    w.continuous.smul hTranslate
  have hI : Integrable (fun k : U n => w k • leftTranslation k f) μ :=
    hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h := ((ContinuousMap.evalCLM ℂ (M := ℂ) x).integral_comp_comm hI).symm
  change (ContinuousMap.evalCLM ℂ (M := ℂ) x) (∫ k, w k • leftTranslation k f ∂μ) = _
  rw [h]
  rfl

/-- Left convolution commutes with each right translation. -/
theorem leftConvolution_rightTranslate (w f : C(U n, ℂ)) (g x : U n) :
    leftConvolution μ w ⟨fun y => f (y * g),
      f.continuous.comp (continuous_id.mul continuous_const)⟩ x =
      leftConvolution μ w f (x * g) := by
  simp only [leftConvolution_apply, ContinuousMap.coe_mk, mul_assoc]

/-- Left convolution preserves each polynomial degree subspace of the input. -/
theorem leftConvolution_mem_inputDegree [IsProbabilityMeasure μ]
    {N : ℕ} (w : C(U n, ℂ)) {f : C(U n, ℂ)}
    (hf : f ∈ continuousDegree n N) : leftConvolution μ w f ∈ continuousDegree n N :=
  compactAverage_mem μ continuous_leftTranslation w
    (continuousDegree n N).closed_of_finiteDimensional fun k =>
      mem_continuousDegree.mpr (left_mem_degreeLE (mem_continuousDegree.mp hf) k⁻¹)

variable [μ.IsMulLeftInvariant] [μ.IsInvInvariant]

/-- The alternate integral in which the kernel is right-translated. -/
theorem leftConvolution_apply_kernel (w f : C(U n, ℂ)) (x : U n) :
    leftConvolution μ w f x = ∫ y, f y * w (x * y⁻¹) ∂μ := by
  rw [leftConvolution_apply]
  calc
    _ = ∫ y, w (x * y) * f ((x * y)⁻¹ * x) ∂μ :=
      (integral_mul_left_eq_self (fun k => w k * f (k⁻¹ * x)) x).symm
    _ = ∫ y, w (x * y⁻¹) * f ((x * y⁻¹)⁻¹ * x) ∂μ :=
      (integral_inv_eq_self _ μ).symm
    _ = _ := by simp only [mul_inv_rev, inv_inv, inv_mul_cancel_right, mul_comm]

/-- A polynomial kernel bounds the degree of every output. -/
theorem leftConvolution_mem_kernelDegree [IsProbabilityMeasure μ]
    {N : ℕ} {w : C(U n, ℂ)} (hw : w ∈ continuousDegree n N)
    (f : C(U n, ℂ)) : leftConvolution μ w f ∈ continuousDegree n N := by
  let W := continuousDegree n N
  let a (y : U n) : C(U n, ℂ) :=
    ⟨fun x => w (x * y⁻¹), w.continuous.comp (continuous_id.mul continuous_const)⟩
  have ha : Continuous a := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact w.continuous.comp (continuous_snd.mul continuous_fst.inv)
  let b (y : U n) := f y • a y
  have hb := (f.continuous.smul ha).integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _) (f := b)
  have hz : leftConvolution μ w f = ∫ y, b y ∂μ := by
    apply ContinuousMap.ext
    intro x
    rw [leftConvolution_apply_kernel]
    change _ = (ContinuousMap.evalCLM ℂ (M := ℂ) x) (∫ y, b y ∂μ)
    rw [← (ContinuousMap.evalCLM ℂ (M := ℂ) x).integral_comp_comm hb]
    rfl
  rw [hz]
  exact (W.restrictScalars ℝ).convex.integral_mem W.closed_of_finiteDimensional
    (Filter.Eventually.of_forall fun y => W.smul_mem (f y)
      (mem_continuousDegree.mpr (right_mem_degreeLE (mem_continuousDegree.mp hw) y⁻¹))) hb

end Measure

end Langlands.Archimedean.UnitaryFinitePolynomial
