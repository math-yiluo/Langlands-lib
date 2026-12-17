import Langlands.BruhatTits.IntegralModels.GeneralLinearIwahoriKernel
import Langlands.Ngo.LinearSpringer.DimensionLengthOfSpectral
import Langlands.GroupScheme.FiniteFreeAlgebraUnitsQuotient
import Langlands.GroupScheme.FiniteFreeAlgebraUnitsCommutative
import Langlands.GroupScheme.Lie.FiniteFreeAlgebraUnitsLie
import Mathlib.RingTheory.LaurentSeries

/-! # Generic isomorphism for the unit group schemes of the spectral order

Base change of unit group schemes of finite free algebras along a ring map, and the fact
that `J → J♭`, induced by the inclusion of the spectral order into its normalization,
becomes an isomorphism over `k((t))` (Ngô 2010, §3.6 and Lemme 3.8.1). -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.GroupScheme.FiniteFreeAlgebraUnits

section BaseChange

variable {R : CommRingCat.{u}} {A : Type u} [Ring A] [Algebra R A]
  {A' : Type u} [Ring A'] [Algebra R A'] {n m : ℕ}
  (b : Module.Basis (Fin n) R A) (b' : Module.Basis (Fin m) R A') (f : A →ₐ[R] A')

/-- A bijective algebra homomorphism induces an isomorphism of unit group schemes. -/
theorem isIso_map_of_bijective (hf : Function.Bijective f) : IsIso (map b b' f) := by
  let e := AlgEquiv.ofBijective f hf
  refine ⟨map b' b e.symm.toAlgHom, ?_, ?_⟩
  · rw [map_comp]
    convert map_id b
    ext x
    exact e.symm_apply_apply x
  · rw [map_comp]
    convert map_id b'
    ext x
    exact e.apply_symm_apply x

variable (R' : CommRingCat.{u}) [Algebra R R']

/-- If `R' ⊗ f` is bijective, the base change of the unit-group map along `Spec R' → Spec R` is an
isomorphism. -/
theorem isIso_baseChange_map_of_bijective
    (h : Function.Bijective (Algebra.TensorProduct.map (AlgHom.id R' R') f)) :
    IsIso ((GroupScheme.baseChange (WeilGm.baseMap R R')).map (map b b' f)) := by
  have := isIso_map_of_bijective (b.baseChange R') (b'.baseChange R') _ h
  have e : (GroupScheme.baseChange (WeilGm.baseMap R R')).map (map b b' f) =
      (baseChangeIso b R').hom ≫
        map (b.baseChange R') (b'.baseChange R') (Algebra.TensorProduct.map (AlgHom.id R' R') f) ≫
          (baseChangeIso b' R').inv := by
    rw [← Category.assoc, ← baseChange_map_comp_baseChangeIso, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [e]
  infer_instance

end BaseChange

end Langlands.GroupScheme.FiniteFreeAlgebraUnits

namespace Langlands.Ngo.LinearSpringer

open Langlands.GroupScheme

/-- Over `k((t))` the order and its normalization agree: `k((t)) ⊗ B → k((t)) ⊗ B♭` is
bijective. -/
theorem laurent_map_orderToNormalization_bijective (hO : SpectralOrderStatement.{u})
    (hN : SpectralNormalizationStatement.{u}) {k : Type u} [Field k]
    (P : Polynomial (PowerSeries k)) (hP : P.Monic) (hd : 0 < P.natDegree)
    (hs : (genericPolynomial P).Separable) :
    Function.Bijective (Algebra.TensorProduct.map (AlgHom.id (LaurentSeries k) (LaurentSeries k))
      (orderToNormalization P hP)) := by
  have hL : ∀ w, Algebra.TensorProduct.map (AlgHom.id (LaurentSeries k) (LaurentSeries k))
      (orderToNormalization P hP) w =
      LinearMap.lTensor (LaurentSeries k) (orderToNormalization P hP).toLinearMap w := fun w => by
    induction w using TensorProduct.inductionOn with
    | tmul s c => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have hinj : Function.Injective (orderToNormalization P hP) :=
    (hO P hP hd hs).2.2.2.2.2.2.2.1
  have : Module.Flat (PowerSeries k) (LaurentSeries k) :=
    IsLocalization.flat (LaurentSeries k) (Submonoid.powers (PowerSeries.X : PowerSeries k))
  refine ⟨fun w w' h => ?_, ?_⟩
  · rw [hL, hL] at h
    exact Module.Flat.lTensor_preserves_injective_linearMap _ hinj h
  · obtain ⟨N, hc⟩ := exists_conductor hO hN P hP hd hs
    have hu : IsUnit (algebraMap (PowerSeries k) (LaurentSeries k) (PowerSeries.X ^ N)) :=
      IsLocalization.map_units (LaurentSeries k)
        (⟨PowerSeries.X ^ N, N, rfl⟩ : Submonoid.powers (PowerSeries.X : PowerSeries k))
    intro w
    induction w using TensorProduct.inductionOn with
    | tmul s y =>
      obtain ⟨c, hc'⟩ := (AlgHom.mem_range _).mp
        (hc (algebraMap (PowerSeries k) (normalization P) (PowerSeries.X ^ N) * y)
          (Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)))
      refine ⟨(s * ↑hu.unit⁻¹) ⊗ₜ c, ?_⟩
      rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, hc', ← Algebra.smul_def,
        ← TensorProduct.smul_tmul, Algebra.smul_def, mul_left_comm, hu.mul_val_inv, mul_one]
    | add x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨c, rfl⟩ := hy
      exact ⟨a + c, map_add _ _ _⟩

/-- The homomorphism `J → J♭` of unit group schemes is an isomorphism over `k((t))`. -/
theorem isIso_baseChange_unitsMap (hO : SpectralOrderStatement.{u})
    (hN : SpectralNormalizationStatement.{u}) {k : Type u} [Field k]
    (P : Polynomial (PowerSeries k)) (hP : P.Monic) (hd : 0 < P.natDegree)
    (hs : (genericPolynomial P).Separable) {n m : ℕ}
    (b : Module.Basis (Fin n) (CommRingCat.of (PowerSeries k)) (B P))
    (b' : Module.Basis (Fin m) (CommRingCat.of (PowerSeries k)) (normalization P)) :
    IsIso ((GroupScheme.baseChange (Spec.algebraMap (PowerSeries k) (LaurentSeries k))).map
      (FiniteFreeAlgebraUnits.map b b' (orderToNormalization P hP))) :=
  FiniteFreeAlgebraUnits.isIso_baseChange_map_of_bijective b b' _
    (CommRingCat.of (LaurentSeries k)) (laurent_map_orderToNormalization_bijective hO hN P hP hd hs)

end Langlands.Ngo.LinearSpringer
