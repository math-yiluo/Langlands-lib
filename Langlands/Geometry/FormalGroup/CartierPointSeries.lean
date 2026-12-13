import Langlands.Geometry.FormalGroup.CartierSeriesSubstitution
import Langlands.GroupScheme.Cartier.FiniteDualMorphism

/-! # Cartier series of a point with fractional series coordinates -/

noncomputable section

open WithConv OrderDual Coalgebra
open scoped TensorProduct

namespace Langlands.DieudonneCovectors.CartierSeries

open GroupScheme.Cartier.FiniteDual

variable {p : ℕ} [Fact p.Prime] {k A : Type*} [Field k]
    [CommRing A] [Bialgebra k A] [Coalgebra.IsCocomm k A] [Module.Finite k A]

private theorem coeff_smul_base (a : k) (x : C p k) (q : ℚ) :
    coeff (a • x) q = a * coeff x q := by
  rw [Algebra.smul_def]
  by_cases h : q < p
  · rw [coeff_mul _ _ h, finsum_eq_single _ 0, coeff_algebraMap, ite_eq_left rfl, sub_zero]
    intro t ht
    rw [coeff_algebraMap, ite_eq_right ht, zero_mul]
  rw [coeff_of_ge _ (le_of_not_gt h), coeff_of_ge _ (le_of_not_gt h), mul_zero]

private def pointFunctional (φ : A →ₐ[k] C p k) (q : ℚ) : Dual k A :=
  toConv {
    toFun := fun a => coeff (φ a) q
    map_add' := by intros; rw [map_add, coeff_add]
    map_smul' := by intros; rw [map_smul, coeff_smul_base]; rfl }

omit [Coalgebra.IsCocomm k A] in
private theorem point_support (φ : A →ₐ[k] C p k) :
    (Function.support (fun q : OrderDual ℚ => pointFunctional φ (ofDual q))).IsPWO := by
  classical
  let b := Module.finBasis k A
  let s := fun i => Function.support (fun q : OrderDual ℚ => coeff (φ (b i)) (ofDual q))
  have hs (u : Finset (Fin (Module.finrank k A))) : (⋃ i ∈ u, s i).IsPWO := by
    induction u using Finset.induction_on with
    | empty => simp
    | insert i u hi ih =>
      rw [Finset.set_biUnion_insert]
      exact (support_pwo _).union ih
  apply (hs Finset.univ).mono
  intro q hq
  by_contra h
  apply hq
  apply WithConv.ext
  apply b.ext
  intro i
  by_contra he
  exact h (Set.mem_iUnion₂.mpr ⟨i, Finset.mem_univ _, he⟩)

/-- The coefficient of the series is the corresponding coefficient functional
on the coordinate algebra. -/
def pointSeries (φ : A →ₐ[k] C p k) : C p (Dual k A) :=
  ofCoeff p (pointFunctional φ) (point_support φ) (by
    intro q h
    by_contra he
    apply h
    apply WithConv.ext
    apply LinearMap.ext
    intro a
    exact not_ne_iff.mp (fun h => he (allowed_of_ne (x := φ a) h)))

@[simp] theorem coeff_pointSeries (φ : A →ₐ[k] C p k) (q : ℚ) (a : A) :
    coeff (pointSeries φ) q a = coeff (φ a) q := by
  rw [pointSeries, coeff_ofCoeff]
  split
  · rfl
  · rename_i h; rw [coeff_of_ge _ (le_of_not_gt h)]; rfl

private theorem coeff_product (φ ψ : A →ₐ[k] C p k) (a b : A) {q : ℚ} (hq : q < p) :
    coeff (φ a * ψ b) q = ∑ i ∈ (finite_pairs (pointSeries φ) (pointSeries ψ) q).toFinset,
      coeff (pointSeries φ) i a * coeff (pointSeries ψ) (q-i) b := by
  simp only [coeff_pointSeries]
  rw [coeff_mul _ _ hq]
  apply finsum_eq_sum_of_support_subset
  intro i hi
  apply ((finite_pairs (pointSeries φ) (pointSeries ψ) q).mem_toFinset).mpr
  change coeff (φ a) i * coeff (ψ b) (q-i) ≠ 0 at hi
  rw [← coeff_pointSeries, ← coeff_pointSeries] at hi
  constructor
  · intro h; rw [h] at hi; exact left_ne_zero_of_mul hi rfl
  · intro h; rw [h] at hi; exact right_ne_zero_of_mul hi rfl

omit [Fact p.Prime] in
private theorem coeff_product_sum {R : Type*} [CommRing R] (x y : C p R)
    {q : ℚ} (hq : q < p) (s : Finset ℚ)
    (hs : ∀ i, coeff x i ≠ 0 → coeff y (q-i) ≠ 0 → i ∈ s) :
    coeff (x * y) q = ∑ i ∈ s, coeff x i * coeff y (q-i) := by
  rw [coeff_mul _ _ hq]
  exact finsum_eq_sum_of_support_subset _ fun i hi =>
    hs i (left_ne_zero_of_mul hi) (right_ne_zero_of_mul hi)

/-- The series is group-like since the point respects multiplication. -/
theorem pointSeries_comul (φ : A →ₐ[k] C p k) :
    map p (S := Dual k A ⊗[k] Dual k A) (Bialgebra.comulAlgHom k (Dual k A)).toRingHom (pointSeries φ) =
      map p (S := Dual k A ⊗[k] Dual k A)
        (Algebra.TensorProduct.includeLeft : Dual k A →ₐ[k] Dual k A ⊗[k] Dual k A).toRingHom
        (pointSeries φ) *
      map p (S := Dual k A ⊗[k] Dual k A)
        (Algebra.TensorProduct.includeRight : Dual k A →ₐ[k] Dual k A ⊗[k] Dual k A).toRingHom
        (pointSeries φ) := by
  apply ext
  intro q
  by_cases hq : q < p
  · rw [coeff_map, coeff_product_sum _ _ hq (finite_pairs (pointSeries φ) (pointSeries φ) q).toFinset
        (by
          intro i hi hj
          rw [coeff_map] at hi hj
          exact ((finite_pairs (pointSeries φ) (pointSeries φ) q).mem_toFinset).mpr
            ⟨fun h => hi (by rw [h, map_zero]),
            fun h => hj (by rw [h, map_zero])⟩)]
    apply tensorDual_ext
    intro a b
    simp only [AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, Bialgebra.comulAlgHom_apply,
      tensorDual_comul, coeff_pointSeries, map_mul, coeff_product φ φ a b hq, coeff_map,
      Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, map_sum, LinearMap.sum_apply,
      tensorDual_tmul]
  rw [coeff_of_ge _ (le_of_not_gt hq), coeff_of_ge _ (le_of_not_gt hq)]

/-- Convolution of two points gives multiplication of the corresponding series. -/
theorem pointSeries_mul (φ ψ : WithConv (A →ₐ[k] C p k)) :
    pointSeries (φ * ψ).ofConv = pointSeries φ.ofConv * pointSeries ψ.ofConv := by
  apply ext
  intro q
  by_cases hq : q < p
  · rw [coeff_product_sum _ _ hq (finite_pairs (pointSeries φ.ofConv) (pointSeries ψ.ofConv) q).toFinset
        (fun i hi hj =>
          ((finite_pairs (pointSeries φ.ofConv) (pointSeries ψ.ofConv) q).mem_toFinset).mpr ⟨hi, hj⟩)]
    apply WithConv.ext
    apply LinearMap.ext
    intro a
    change coeff (pointSeries (φ * ψ).ofConv) q a = _
    rw [coeff_pointSeries, AlgHom.convMul_apply]
    rw [WithConv.ofConv_sum, LinearMap.sum_apply]
    simp only [LinearMap.convMul_apply]
    generalize comul (R := k) a = t
    induction t using TensorProduct.inductionOn with
    | tmul a b =>
      simp only [Algebra.TensorProduct.lift_tmul, TensorProduct.map_tmul, LinearMap.mul'_apply]
      exact coeff_product φ.ofConv ψ.ofConv a b hq
    | add x y hx hy => rw [map_add, coeff_add, hx, hy]; simp only [map_add, Finset.sum_add_distrib]
  rw [coeff_of_ge _ (le_of_not_gt hq), coeff_of_ge _ (le_of_not_gt hq)]

theorem pointSeries_one : pointSeries (1 : WithConv (A →ₐ[k] C p k)).ofConv = 1 := by
  apply ext
  intro q
  apply WithConv.ext
  apply LinearMap.ext
  intro a
  rw [coeff_pointSeries, AlgHom.convOne_apply, coeff_algebraMap, coeff_one]
  split <;> rfl

/-- The series realization of points as a monoid homomorphism. -/
def pointSeriesHom : WithConv (A →ₐ[k] C p k) →* C p (Dual k A) where
  toFun φ := pointSeries φ.ofConv
  map_one' := pointSeries_one
  map_mul' := pointSeries_mul

theorem pointSeries_injective : Function.Injective (pointSeries (A := A) (p := p) (k := k)) := by
  intro φ ψ h
  apply AlgHom.ext
  intro a
  apply ext
  intro q
  rw [← coeff_pointSeries, ← coeff_pointSeries, h]

variable {B : Type*} [CommRing B] [Bialgebra k B] [Coalgebra.IsCocomm k B] [Module.Finite k B]

theorem pointSeries_comp (φ : B →ₐ[k] C p k) (f : A →ₐc[k] B) :
    pointSeries (φ.comp f.toAlgHom) =
      map p (S := Dual k A) (dualBialgHom f).toAlgHom.toRingHom (pointSeries φ) := by
  apply ext
  intro q
  rw [coeff_map]
  apply WithConv.ext
  apply LinearMap.ext
  intro a
  change coeff (pointSeries (φ.comp f.toAlgHom)) q a = dualBialgHom f (coeff (pointSeries φ) q) a
  rw [coeff_pointSeries, dualBialgHom_apply, coeff_pointSeries]
  rfl

end Langlands.DieudonneCovectors.CartierSeries
