import Langlands.Covering.KazhdanPatterson.KPTraceSpinTrace
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Reflection symmetry of continuous families of spin lifts -/

namespace Langlands.KazhdanPatterson

open CliffordAlgebra Matrix
open Langlands.QuadraticForm (cliffordOrthogonalBasis)
open Langlands.QuadraticForm.CliffordSpinLift

private noncomputable local instance : Invertible (2 : ℝ) := invertibleOfNonzero (by norm_num)
attribute [local instance] starRingOfComm

variable {m : ℕ}

local notation "Q" => (realSpinForm m)
local notation "V" => (Fin m → ℝ)
local notation "B" => (Pi.basisFun ℝ (Fin m))
local notation "E" => (cliffordOrthogonalBasis Q B)
local notation "e" => (fun i => ι Q (B i))
local notation "Spin" => (RealCliffordSpin m)
local notation "A" => (CliffordAlgebra Q)
local notation "πₛ" => (realCliffordSpinProjection m)

private noncomputable local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : Module.Finite ℝ A := Module.Finite.of_basis E
private local instance : IsTopologicalRing A := IsModuleTopology.isTopologicalRing ℝ A

/-- Reflection reversing just coordinate `i`. -/
def realSpinReflection (i : Fin m) : Matrix (Fin m) (Fin m) ℝ :=
  diagonal (fun j => if i = j then -1 else 1)

@[simp] theorem realSpinReflection_sq (i : Fin m) :
    realSpinReflection i * realSpinReflection i = 1 := by
  rw [realSpinReflection, diagonal_mul_diagonal]
  simp [apply_ite (fun a : ℝ => a * a)]

private theorem spin_basis_sq (i : Fin m) : e i * e i = 1 := by
  rw [ι_sq_scalar, realSpinForm_basis, map_one]

private theorem spin_basis_mul (i : Fin m) (v : V) :
    e i * ι Q v = -(ι Q (realSpinReflection i *ᵥ v) * e i) := by
  let f := (LinearMap.mulLeft ℝ (e i)).comp (ι Q)
  let g := (LinearMap.mulRight ℝ (e i)).comp ((ι Q).comp (realSpinReflection i).mulVecLin)
  have h : f = -g := by
    apply (B).ext
    intro j
    change e i * e j = -(ι Q (realSpinReflection i *ᵥ B j) * e i)
    have hd : realSpinReflection i *ᵥ B j = if i = j then -(B j) else B j := by
      rw [realSpinReflection, Pi.basisFun_apply, diagonal_mulVec_single, mul_one]
      split
      · ext k
        by_cases h : k = j <;> simp [h]
      · rfl
    rw [hd]
    split
    · next h => rw [h, map_neg, neg_mul, neg_neg]
    · next h => rw [ι_mul_ι_comm, realSpinForm_basis_orthogonal m i j h, map_zero, zero_sub]
  exact DFunLike.congr_fun h v

private theorem spin_basis_intertwine (i : Fin m) (s r : Spin)
    (h : realSpinReflection i * (πₛ s).val = (πₛ r).val * realSpinReflection i)
    (v : V) :
    (e i * (unit Q s : A) * e i) * ι Q v =
      ι Q (vectorAction Q r v) * (e i * (unit Q s : A) * e i) := by
  have hv : realSpinReflection i *ᵥ vectorAction Q s (realSpinReflection i *ᵥ v) =
      vectorAction Q r v := by
    have hm := congrArg (fun M : Matrix (Fin m) (Fin m) ℝ => (M * realSpinReflection i) *ᵥ v) h
    rw [Matrix.mul_assoc (πₛ r).val, realSpinReflection_sq, Matrix.mul_one,
      ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, realCliffordSpinProjection_val,
      realCliffordSpinProjection_val, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec] at hm
    exact hm
  rw [mul_assoc, spin_basis_mul, mul_neg, ← mul_assoc, mul_assoc (e i), unit_mul_vector,
    ← mul_assoc (e i), spin_basis_mul, hv, neg_mul, neg_mul, neg_neg]
  simp only [mul_assoc]

private noncomputable def reflectedSpin (i : Fin m) (s r : Spin)
    (h : realSpinReflection i * (πₛ s).val = (πₛ r).val * realSpinReflection i) :
    Spin := by
  let d : Aˣ := ⟨e i, e i, spin_basis_sq i, spin_basis_sq i⟩
  refine ⟨⟨d * unit Q s * d, vectorAction Q r⟩, ?_, ?_, det_vectorAction Q r,
    spin_basis_intertwine i s r h⟩
  · change involute (e i * (unit Q s : A) * e i) = e i * (unit Q s : A) * e i
    rw [map_mul, map_mul, involute_ι, involute_unit, neg_mul, neg_mul_neg]
  · change reverse (e i * (unit Q s : A) * e i) * (e i * (unit Q s : A) * e i) = 1
    rw [reverse.map_mul, reverse.map_mul, reverse_ι]
    simp only [mul_assoc]
    rw [← mul_assoc (e i) (e i), spin_basis_sq, one_mul, ← mul_assoc (reverse _),
      reverse_mul_unit, one_mul, spin_basis_sq]

/-- If the projected rotations intertwine a coordinate reflection and both lift
families start at the identity, conjugation by the Clifford vector intertwines
the lifts. -/
theorem realSpinUnit_reflection {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (i : Fin m) {s r : X → Spin} (hs : Continuous s) (hr : Continuous r) (o : X)
    (hs₀ : s o = 1) (hr₀ : r o = 1)
    (h : ∀ v, realSpinReflection i * (πₛ (s v)).val = (πₛ (r v)).val * realSpinReflection i)
    (v : X) : (unit Q (r v) : A) = e i * (unit Q (s v) : A) * e i := by
  let f := fun w => reflectedSpin i (s w) (r w) (h w)
  have hc : Continuous f := by
    apply continuous_induced_rng.mpr
    change Continuous fun w => (e i * (unit Q (s w) : A) * e i, πₛ (r w))
    exact (((continuous_const (y := e i)).mul ((continuous_realSpinUnit m).comp hs)).mul
      (continuous_const (y := e i))).prodMk ((continuous_realCliffordSpinProjection m).comp hr)
  have hf : r = f := by
    refine (realCliffordSpinProjection_isCoveringMap m).eq_of_comp_eq hr hc rfl o ?_
    apply Subtype.ext
    apply Prod.ext
    · apply Units.ext
      change (unit Q (r o) : A) = e i * (unit Q (s o) : A) * e i
      rw [hr₀, hs₀, map_one, Units.val_one, mul_one, spin_basis_sq]
    · rfl
  exact congrArg (fun z : Spin => (unit Q z : A)) (congrFun hf v)

theorem realSpinUnit_reflection_coord {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (i : Fin m) {s r : X → Spin} (hs : Continuous s) (hr : Continuous r) (o : X)
    (hs₀ : s o = 1) (hr₀ : r o = 1)
    (h : ∀ v, realSpinReflection i * (πₛ (s v)).val = (πₛ (r v)).val * realSpinReflection i)
    (v : X) (T : Finset (Fin m)) :
    (E).coord T (unit Q (r v) : A) =
      (if i ∈ T then -1 else (1 : ℝ)) * (E).coord T (unit Q (s v) : A) := by
  rw [realSpinUnit_reflection i hs hr o hs₀ hr₀ h, ← realCliffordScalar_reflect_coord,
    involute_unit]

open MeasureTheory

/-- In an integral invariant under the parameter changes inducing coordinate reflections,
one may replace the Clifford unit by its scalar part inside any linear functional. -/
theorem integral_realSpinUnit {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
    {s : X → Spin} (hs : Continuous s) (o : X) (hs₀ : s o = 1)
    {g : X → ℂ} (hg : Integrable g μ)
    (h : ∀ i : Fin m, ∃ f : X → X, Continuous f ∧ MeasurePreserving f μ μ ∧ f o = o ∧
      (∀ v, g (f v) = g v) ∧
      ∀ v, realSpinReflection i * (πₛ (s v)).val = (πₛ (s (f v))).val * realSpinReflection i)
    (p : A →ₗ[ℝ] ℂ) :
    (∫ v, p (unit Q (s v)) * g v ∂μ) = p 1 * ∫ v, realSpinTrace m (s v) • g v ∂μ := by
  let c (T : Finset (Fin m)) (z : Spin) := (E).coord T (unit Q z : A)
  let G (T : Finset (Fin m)) (v : X) := c T (s v) • g v
  have hG (T : Finset (Fin m)) : Integrable (G T) μ := by
    have hc : Continuous (c T) :=
      (IsModuleTopology.continuous_of_linearMap ((E).coord T)).comp (continuous_realSpinUnit m)
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
    exact hg.bdd_smul C (hc.comp hs).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => hC (s v) (Set.mem_univ _))
  have hzero (T : Finset (Fin m)) (hT : T ≠ ∅) : ∫ v, G T v ∂μ = 0 := by
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hT
    obtain ⟨f, hf, hμ, ho, hgf, hπ⟩ := h i
    have he (v) : G T (f v) = -G T v := by
      have hh := realSpinUnit_reflection_coord i hs (hs.comp hf) o hs₀
        (by simp [ho, hs₀]) hπ v T
      simp only [Function.comp_apply, ite_eq_left hi, neg_one_mul] at hh
      simp only [G, c, hgf, hh, neg_smul]
    have hint := integral_map hμ.measurable.aemeasurable
      (f := G T) (by rw [hμ.map_eq]; exact (hG T).aestronglyMeasurable)
    rw [hμ.map_eq] at hint
    simp only [he, integral_neg] at hint
    apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
    rw [two_mul, mul_zero, ← sub_neg_eq_add, ← hint, sub_self]
  have hexp (v : X) : p (unit Q (s v)) * g v = ∑ T, p (E T) * G T v := by
    conv_lhs => rw [← (E).sum_repr (unit Q (s v) : A), map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun T _ => ?_
    dsimp only [G]
    rw [map_smul, smul_mul_assoc, mul_smul_comm]
    rfl
  simp_rw [hexp]
  rw [integral_finsetSum _ fun T _ => (hG T).const_mul (p (E T))]
  simp_rw [integral_const_mul]
  rw [Finset.sum_eq_single ∅]
  · have hE : E ∅ = 1 := by
      simp [QuadraticForm.cliffordOrthogonalBasis_apply Q B (realSpinForm_basis_orthogonal m)]
    rw [hE]
    rfl
  · intro T _ hT
    rw [hzero T hT, mul_zero]
  · simp

end Langlands.KazhdanPatterson
