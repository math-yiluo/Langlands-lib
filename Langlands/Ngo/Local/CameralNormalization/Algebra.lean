import Langlands.LocalField.TameLaurentCoordinates
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Etale.Pi

/-! # Splitting a finite algebra and detecting the closed points of its integral model -/

set_option autoImplicit false
noncomputable section

open scoped TensorProduct
open Langlands.LocalField.TameLaurent

namespace Langlands.Ngo.Local.CameralNormalization

/-- A full set of distinct points over an extension field splits a finite algebra. -/
theorem etale_of_points {F A L W : Type*} [Field F] [CommRing A] [Algebra F A]
    [FiniteDimensional F A] [Field L] [Algebra F L] [Finite W]
    (x : W → A →ₐ[F] L) (hx : Function.Injective x) (hd : Module.finrank F A = Nat.card W) :
    Algebra.Etale F A := by
  classical
  let _ := Fintype.ofFinite W
  let e : (A →ₐ[F] L) ≃ (L ⊗[F] A →ₐ[L] L) := Algebra.TensorProduct.liftEquivRight F L A L
  let y := e ∘ x
  have hl := (linearIndependent_algHom_toLinearMap L (L ⊗[F] A) L).comp y (e.injective.comp hx)
  have hdim : Fintype.card W = Module.finrank L (Module.Dual L (L ⊗[F] A)) := by
    rw [Subspace.dual_finrank_eq, Module.finrank_baseChange, hd, Nat.card_eq_fintype_card]
  let b := basisOfLinearIndependentOfCardEqFinrank' _ hl hdim
  have hi : Function.Injective (AlgHom.pi y) := by
    intro a a' h
    apply (Module.bijective_dual_eval L (L ⊗[F] A)).injective
    apply b.ext
    intro i
    rw [show b i = (y i).toLinearMap from
      congrFun (coe_basisOfLinearIndependentOfCardEqFinrank' _ hl hdim) i]
    exact congrFun h i
  have he : Module.finrank L (L ⊗[F] A) = Module.finrank L (W → L) := by
    rw [Module.finrank_baseChange, hd, Module.finrank_pi, Nat.card_eq_fintype_card]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (AlgHom.pi y).toLinearMap) he).mp hi
  have : Algebra.Etale L (L ⊗[F] A) :=
    Algebra.Etale.of_equiv (AlgEquiv.ofBijective (AlgHom.pi y) ⟨hi, hs⟩).symm
  exact Algebra.Etale.of_etale_tensorProduct_of_faithfullyFlat L

/-- The integer ring in tame coordinates has just one point over the closed point
of the base disc. Any series with nonzero residue is a unit. -/
theorem unique_residue {K L : Type*} [Field K] [Field L]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L] [FiniteDimensional (LaurentSeries K) L]
    (c : Coordinates K L) :
    letI := (PowerSeries.constantCoeff : PowerSeries K →+* K).toAlgebra
    ∃ s : integralClosure (PowerSeries K) L →ₐ[PowerSeries K] K,
      Function.Surjective s ∧ ∀ t : integralClosure (PowerSeries K) L →ₐ[PowerSeries K] K, t = s := by
  let := (PowerSeries.constantCoeff : PowerSeries K →+* K).toAlgebra
  let D := integralClosure (PowerSeries K) L
  let s : D →ₐ[PowerSeries K] K :=
    { PowerSeries.constantCoeff.comp c.integerEquiv.toRingHom with
      commutes' := fun a => by
        change PowerSeries.constantCoeff (c.integerEquiv (algebraMap (PowerSeries K) D a)) = _
        rw [c.integerEquiv_base, PowerSeries.constantCoeff_expand]
        rfl }
  let j (k : K) := algebraMap (PowerSeries K) D (PowerSeries.C k)
  have hj (t : D →ₐ[PowerSeries K] K) (k : K) : t (j k) = k :=
    (t.commutes _).trans (PowerSeries.constantCoeff_C k)
  refine ⟨s, fun k => ⟨j k, hj s k⟩, ?_⟩
  intro t
  ext b
  by_contra h
  have hu : IsUnit (b - j (t b)) := by
    apply (isUnit_map_iff c.integerEquiv _).mp
    rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_ne_zero]
    change s (b - j (t b)) ≠ 0
    rw [map_sub, hj]
    exact sub_ne_zero.mpr (Ne.symm h)
  exact (hu.map t).ne_zero (by rw [map_sub, hj, sub_self])

/-- A field-valued point factors through one of finitely many jointly injective
quotients. If the quotient has a unique point, this determines the map. -/
theorem residue_of_quotients {R B D K W : Type*} [CommRing R] [CommRing B] [CommRing D]
    [Field K] [Algebra R B] [Algebra R D] [Algebra R K] [Finite W]
    (r : W → B →ₐ[R] D) (hr : ∀ w, Function.Surjective (r w))
    (hi : ∀ z : B, (∀ w, r w z = 0) → z = 0)
    (s : D →ₐ[R] K) (hs : ∀ t : D →ₐ[R] K, t = s) (q : B →ₐ[R] K) :
    ∃ w, ∀ z, q z = s (r w z) := by
  classical
  let _ := Fintype.ofFinite W
  have h : ∃ w, ∀ z, r w z = 0 → q z = 0 := by
    by_contra! h
    choose z hz hn using h
    have he : ∏ w, z w = 0 := hi _ fun w => by
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ w) (hz w)
    exact (Finset.prod_ne_zero_iff.mpr fun w _ => hn w) (by rw [← map_prod, he, map_zero])
  obtain ⟨w, hw⟩ := h
  have hk : RingHom.ker (r w).toRingHom ≤ RingHom.ker q.toRingHom := fun z => hw z
  refine ⟨w, fun z => ?_⟩
  rw [← hs (AlgHom.liftOfSurjective (r w) (hr w) q hk), AlgHom.liftOfSurjective_apply]

end Langlands.Ngo.Local.CameralNormalization
