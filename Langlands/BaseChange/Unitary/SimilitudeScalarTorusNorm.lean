import Langlands.BaseChange.Unitary.SimilitudeScalarTorus
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # The norm on scalar torus coordinates -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped NNReal

namespace Langlands.BaseChange.Unitary

open Module MeasureTheory

variable {I J : Type} [Fintype I] [Fintype J]

/-- Sum real logarithms along each cyclic fibre. -/
def similitudeScalarNormLog (l : ℕ) :
    SimilitudeScalarLogHyperplane (I × Fin l) →ₗ[ℝ] SimilitudeScalarLogHyperplane I :=
  ((LinearMap.pi fun i : I => ∑ s : Fin l, LinearMap.proj (i, s)).comp
    (SimilitudeScalarLogHyperplane (I × Fin l)).subtype).codRestrict _ (fun y => by
      rw [mem_similitudeScalarLogHyperplane]
      simp only [LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.sum_apply,
        LinearMap.proj_apply, Submodule.subtype_apply]
      rw [← Fintype.sum_prod_type]
      exact (mem_similitudeScalarLogHyperplane y.val).mp y.property)

theorem similitudeScalarNormLog_apply (l : ℕ) (y : SimilitudeScalarLogHyperplane (I × Fin l))
    (i : I) : (similitudeScalarNormLog l y).val i = ∑ s : Fin l, y.val (i, s) := by
  simp [similitudeScalarNormLog, LinearMap.sum_apply]

variable [Nonempty I] {l : ℕ} [NeZero l]

/-- Multiplication along the cyclic fibres becomes addition on centered
logarithms. -/
theorem similitudeScalarLog_norm (x : SimilitudeArchScalars (I × Fin l)) :
    (similitudeScalarLog (similitudeArchScalarNorm l x)).toAdd =
      similitudeScalarNormLog l (similitudeScalarLog x).toAdd := by
  have hlog (i : I) : Real.log (((similitudeArchScalarNorm l x i) : ℝ≥0) : ℝ) =
      ∑ s : Fin l, Real.log ((x (i, s) : ℝ≥0) : ℝ) := by
    simp only [similitudeArchScalarNorm, Units.coe_prod, NNReal.coe_prod]
    apply Real.log_prod
    intro s _
    exact_mod_cast (x (i, s)).ne_zero
  apply Subtype.ext
  funext i
  rw [similitudeScalarLog_apply, similitudeScalarNormLog_apply]
  simp only [hlog, similitudeScalarLog_apply]
  have hsum := Fintype.sum_prod_type (fun p : I × Fin l => Real.log ((x p : ℝ≥0) : ℝ))
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hsum,
    Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
  have hI : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hl : (l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne l)
  field_simp

omit [Fintype I] [Nonempty I] in
private theorem scalarNorm_surjective : Function.Surjective (similitudeArchScalarNorm (J := I) l) := by
  classical
  intro y
  refine ⟨fun p => if p.2 = 0 then y p.1 else 1, funext fun i => ?_⟩
  simp [similitudeArchScalarNorm]

/-- The torus homomorphism specified by the integral matrix of a scalar
norm in the two chosen bases. -/
def similitudeScalarTorusNorm (m : Fin (Fintype.card J - 1) → Fin (Fintype.card I - 1) → ℤ) :
    SimilitudeArchScalarTorus J →ₜ* SimilitudeArchScalarTorus I where
  toFun x j := ∏ i, x i ^ m i j
  map_one' := funext fun _ => by simp
  map_mul' x y := funext fun _ => by simp only [Pi.mul_apply, mul_zpow, Finset.prod_mul_distrib]
  continuous_toFun := continuous_pi fun j =>
    continuous_finsetProd _ fun i _ => (continuous_zpow (m i j)).comp (continuous_apply i)

variable (b : Basis (Fin (Fintype.card I - 1)) ℝ (SimilitudeScalarLogHyperplane I))
  (c : Basis (Fin (Fintype.card (I × Fin l) - 1)) ℝ (SimilitudeScalarLogHyperplane (I × Fin l)))
  (m : Fin (Fintype.card (I × Fin l) - 1) → Fin (Fintype.card I - 1) → ℤ)
  (hm : ∀ i j, b.repr (similitudeScalarNormLog l (c i)) j = m i j)

include hm in
theorem similitudeScalarTorusNorm_compatible (x : SimilitudeArchScalars (I × Fin l)) :
    similitudeScalarTorusNorm m (similitudeScalarTorus c x) =
      similitudeScalarTorus b (similitudeArchScalarNorm l x) := by
  funext j
  change (∏ i, similitudeScalarTorus c x i ^ m i j) =
    similitudeScalarTorus b (similitudeArchScalarNorm l x) j
  simp only [similitudeScalarTorus_apply, similitudeScalarLog_norm]
  let y := (similitudeScalarLog x).toAdd
  have hsum : b.repr (similitudeScalarNormLog l y) j =
      ∑ i, c.repr y i * m i j := by
    let f := (LinearMap.proj j).comp (b.equivFun.toLinearMap.comp (similitudeScalarNormLog l))
    change f y = _
    calc
      f y = f (∑ i, c.repr y i • c i) := congrArg f (c.sum_repr y).symm
      _ = _ := by
        simp only [map_sum, map_smul, smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ => congrArg (fun t => c.repr y i * t) (hm i j)
  change (∏ i, Circle.exp ((2 * Real.pi) * c.repr y i) ^ m i j) =
    Circle.exp ((2 * Real.pi) * b.repr (similitudeScalarNormLog l y) j)
  rw [hsum, Finset.mul_sum]
  have h (i : Fin (Fintype.card (I × Fin l) - 1)) :
      (2 * Real.pi) * (c.repr y i * m i j) = (m i j : ℝ) * ((2 * Real.pi) * c.repr y i) := by
    ring
  simp only [h]
  calc
    _ = ∏ i, Circle.exp ((m i j : ℝ) * ((2 * Real.pi) * c.repr y i)) :=
      Finset.prod_congr rfl fun i _ => (Circle.exp_intCast_mul _ _).symm
    _ = _ := by
      change _ = (Circle.expHom (∑ i, (m i j : ℝ) * ((2 * Real.pi) * c.repr y i))).toMul
      rw [map_sum, toMul_sum]
      rfl

include hm in
theorem similitudeScalarTorusNorm_surjective : Function.Surjective (similitudeScalarTorusNorm m) := by
  intro y
  obtain ⟨x, hx⟩ := similitudeScalarTorus_surjective b y
  obtain ⟨z, rfl⟩ := scalarNorm_surjective (l := l) x
  exact ⟨similitudeScalarTorus c z, (similitudeScalarTorusNorm_compatible b c m hm _).trans hx⟩

section Haar

variable (A : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
  [CompactSpace A] [MeasurableSpace A] [BorelSpace A]

/-- Haar measure on a compact group normalized to mass one. -/
def similitudeProbabilityHaar : Measure A :=
  Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts A)

instance : (similitudeProbabilityHaar A).IsHaarMeasure := by
  unfold similitudeProbabilityHaar
  infer_instance

instance : IsProbabilityMeasure (similitudeProbabilityHaar A) where
  measure_univ := by
    rw [similitudeProbabilityHaar, ← TopologicalSpace.PositiveCompacts.coe_top, Measure.haarMeasure_self]

end Haar

include hm in
theorem similitudeScalarTorusNorm_haar :
    Measure.map (similitudeScalarTorusNorm m) (similitudeProbabilityHaar _) =
      similitudeProbabilityHaar _ :=
  (MonoidHom.measurePreserving (similitudeScalarTorusNorm m).continuous
    (similitudeScalarTorusNorm_surjective b c m hm) (by simp)).map_eq

end Langlands.BaseChange.Unitary
