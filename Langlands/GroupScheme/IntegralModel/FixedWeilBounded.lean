import Langlands.GroupScheme.IntegralModel.FiniteTypeNeron
import Langlands.GroupScheme.FixedWeil
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.RingTheory.Etale.Basic

/-! # Bounded points of a fixed Weil restriction over a normal cover -/

set_option autoImplicit false
noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.GroupScheme.IntegralModel

section Units

variable (R B : Type*) {D : Type*} [CommRing R] [IsNoetherianRing R] [CommRing B] [CommRing D]
  [Algebra R D] [Algebra R B] [Algebra B D] [IsScalarTower R B D]
  [Module.Finite R B] [IsIntegralClosure B R D]

/-- An element whose nonnegative powers lie in one finite module is integral. -/
theorem integral_of_powers_mem_fg (x : D) {S : Submodule R D} (hS : S.FG)
    (hx : ∀ n : ℕ, x ^ n ∈ S) : IsIntegral R x := by
  apply IsIntegral.of_mem_of_fg (Algebra.adjoin R ({x} : Set D)) _ x
    (Algebra.subset_adjoin (Set.mem_singleton x))
  apply hS.of_le
  rw [Algebra.adjoin_eq_span, ← Submonoid.powers_eq_closure, Submodule.span_le]
  rintro _ ⟨n, rfl⟩
  exact hx n

/-- For a module-finite integral closure, a subgroup of units lies in a finite
submodule exactly when its elements lift to units of the integral closure. -/
theorem bounded_units_iff (H : Subgroup Dˣ) :
    (∃ S : Submodule R D, S.FG ∧ ∀ z ∈ H, (z : D) ∈ S) ↔
      H ≤ (Units.map (algebraMap B D).toMonoidHom).range := by
  constructor
  · rintro ⟨S, hS, h⟩
    have hint (z : Dˣ) (hz : z ∈ H) : IsIntegral R (z : D) := by
      apply integral_of_powers_mem_fg R _ hS
      intro n
      rw [← Units.val_pow_eq_pow_val]
      exact h _ (H.pow_mem hz n)
    intro z hz
    obtain ⟨x,hx⟩ := (IsIntegralClosure.isIntegral_iff (A := B)).mp (hint z hz)
    obtain ⟨y,hy⟩ := (IsIntegralClosure.isIntegral_iff (A := B)).mp (hint _ (H.inv_mem hz))
    have hxy : x * y = 1 := by
      apply IsIntegralClosure.algebraMap_injective B R D
      rw [map_mul, hx, hy, Units.mul_inv, map_one]
    exact ⟨⟨x,y,hxy,(mul_comm _ _).trans hxy⟩, Units.ext hx⟩
  · intro h
    let f := (IsScalarTower.toAlgHom R B D).toLinearMap
    refine ⟨LinearMap.range f, ?_, ?_⟩
    · exact Submodule.fg_range f
    · intro z hz
      obtain ⟨x, rfl⟩ := h hz
      exact ⟨(x : B), rfl⟩

end Units

/-- The normal fixed Weil model realizes the greatest bounded subgroup, and
its quotient on generic points is a finitely generated free abelian group. -/
def FixedWeilBoundedStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K]
    (B : Type u) [CommRing B] [Algebra (PowerSeries K) B]
    [Module.Finite (PowerSeries K) B] [Module.Free (PowerSeries K) B]
    [IsIntegralClosure B (PowerSeries K) (B ⊗[PowerSeries K] LaurentSeries K)]
    [Algebra.Etale (LaurentSeries K) (LaurentSeries K ⊗[PowerSeries K] B)]
    (X : Type u) [AddCommGroup X] [Module.Finite ℤ X] [Module.Free ℤ X]
    (W : Type v) [Group W] [Finite W], IsUnit (Nat.card W : K) →
    ∀ (ρ : W →* (B →ₐ[PowerSeries K] B)) (τ : W →* (X ≃ₗ[ℤ] X))
      (T : GroupScheme (Spec (CommRingCat.of (LaurentSeries K)))) [IsAffine T.X.left]
      (M : IntegralModel (PowerSeries K) (LaurentSeries K) T),
      (M.group.affinePointFunctor ≅ FixedWeil.pointFunctor ρ τ) →
      M.HasGreatestBoundedPoints ∧
      ∃ (n : ℕ) (v : rationalPoints T →* (Fin n → Multiplicative ℤ)),
        Function.Surjective v ∧ v.ker = M.integralPoints

end Langlands.GroupScheme.IntegralModel
