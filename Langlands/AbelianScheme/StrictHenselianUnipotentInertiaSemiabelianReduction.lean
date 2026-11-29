import Langlands.AbelianScheme.StrictHenselianUnipotentInertiaSemiabelianStatement
import Langlands.AbelianScheme.StrictHenselianEchelonTwoInertiaStatement
import Langlands.AbelianScheme.StrictHenselianEchelonTwoSemiabelianStatement

/-! # The Galois criterion over a strictly Henselian trait from echelon two

`StrictHenselianUnipotentInertiaSemiabelianReductionStatement` says that the unipotence of
echelon two of an open subgroup of inertia (`StrictHenselianEchelonTwoInertiaStatement`) and
the Galois criterion for inertia of echelon two
(`StrictHenselianEchelonTwoSemiabelianStatement`) imply the Galois criterion for unipotent
inertia (`StrictHenselianUnipotentInertiaSemiabelianStatement`), at the same universe.
The module proves it.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing
open Langlands.AlgebraicGeometry.FiniteEtale

namespace Langlands.AbelianScheme

/-- Unipotence of echelon two of an open subgroup of inertia and the Galois criterion for
inertia of echelon two imply the Galois criterion for unipotent inertia, over a strictly
Henselian trait. -/
def StrictHenselianUnipotentInertiaSemiabelianReductionStatement : Prop :=
  StrictHenselianEchelonTwoInertiaStatement.{u} →
    StrictHenselianEchelonTwoSemiabelianStatement.{u} →
      StrictHenselianUnipotentInertiaSemiabelianStatement.{u}

section LinearAlgebra

variable {R : Type*} [Ring R]

/-- If `u - 1` is nilpotent and `m` is invertible in `R`, then `1 + u + ⋯ + u ^ (m - 1)` is a
unit: it is `m` plus a nilpotent element commuting with `m`. -/
theorem isUnit_geom_sum_of_isNilpotent_sub_one {x : R} (hx : IsNilpotent (x - 1)) {m : ℕ}
    (hm : IsUnit (m : R)) : IsUnit (∑ i ∈ Finset.range m, x ^ i) := by
  have hsum : ∑ i ∈ Finset.range m, x ^ i =
      (m : R) + (x - 1) * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range i, x ^ j := by
    rw [Finset.mul_sum]
    have : ∀ i ∈ Finset.range m, (x - 1) * ∑ j ∈ Finset.range i, x ^ j = x ^ i - 1 :=
      fun i _ => mul_geom_sum x i
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib]
    simp
  have hcomm : Commute (x - 1) (∑ i ∈ Finset.range m, ∑ j ∈ Finset.range i, x ^ j) :=
    Commute.sum_right _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ =>
      ((Commute.self_pow x j).sub_left (Commute.one_left _))
  have hnil : IsNilpotent
      ((x - 1) * ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range i, x ^ j) :=
    hcomm.isNilpotent_mul_right hx
  rw [hsum]
  exact hnil.isUnit_add_left_of_commute hm (Nat.cast_commute m _).symm

/-- In a ring where `m` and `n` are invertible, if `x - 1` and `y - 1` are nilpotent and
`(x ^ m - 1) (y ^ n - 1) = 0`, then `(x - 1) (y - 1) = 0`. Indeed
`x ^ m - 1 = (1 + x + ⋯ + x ^ (m - 1)) (x - 1)` and
`y ^ n - 1 = (y - 1) (1 + y + ⋯ + y ^ (n - 1))`, with both geometric sums units. -/
theorem sub_one_mul_sub_one_eq_zero_of_pow {x y : R} (hx : IsNilpotent (x - 1))
    (hy : IsNilpotent (y - 1)) {m n : ℕ} (hm : IsUnit (m : R)) (hn : IsUnit (n : R))
    (h : (x ^ m - 1) * (y ^ n - 1) = 0) : (x - 1) * (y - 1) = 0 := by
  rw [← geom_sum_mul x m, ← mul_geom_sum y n, mul_assoc, ← mul_assoc (x - 1),
    (isUnit_geom_sum_of_isNilpotent_sub_one hx hm).mul_right_eq_zero,
    (isUnit_geom_sum_of_isNilpotent_sub_one hy hn).mul_left_eq_zero] at h
  exact h

end LinearAlgebra

/-- Proof of the reduction. Let `W`, `L`, `A`, `N` and `ℓ` be as in the Galois criterion,
with every element of the fundamental group acting unipotently on the rational `ℓ`-adic Tate
module. The criterion for echelon two applies once `(g - 1) (h - 1) = 0` for all `g` and `h`
at every geometric point. The echelon-two statement gives an open subgroup `H` of the
fundamental group on which this holds. The fundamental group is compact, so `H` has finite
index and there are positive `m`, `n` with `g ^ m` and `h ^ n` in `H`. Then
`(g ^ m - 1) (h ^ n - 1) = 0`, and `sub_one_mul_sub_one_eq_zero_of_pow` gives
`(g - 1) (h - 1) = 0`, since `m` and `n` are invertible in the `ℚ_ℓ`-linear endomorphisms. -/
theorem strictHenselianUnipotentInertiaSemiabelianReduction :
    StrictHenselianUnipotentInertiaSemiabelianReductionStatement.{u} := by
  intro h37 h35 W L _ _ _ _ _ _ _ _ A N ℓ _ hℓ hunip
  refine h35 W L A N ℓ hℓ ?_
  intro Ω _ _ s hu g h
  obtain ⟨H, hH⟩ := h37 W L A ℓ hℓ Ω s hu
  have hfin : (H : Subgroup (FundamentalGroup s (geometricFiberFinite s))).index ≠ 0 :=
    Subgroup.index_ne_zero_of_finite
  obtain ⟨m, hm, -, hgm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hfin g
  obtain ⟨n, hn, -, hhn⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hfin h
  let ρ : FundamentalGroup s (geometricFiberFinite s) →*
      Module.End ℚ_[ℓ] (Tate.PrimeAdic.Rational A (Over.mk s) ℓ) :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
      (Tate.PrimeAdic.rationalMonodromyRepresentation s
        (geometricFiberFinite s) torsionFiniteEtale A ℓ hu)
  have key : (ρ g ^ m - 1) * (ρ h ^ n - 1) = 0 := by
    rw [← map_pow, ← map_pow]
    exact hH _ hgm _ hhn
  have hunit : ∀ k : ℕ, 0 < k →
      IsUnit ((k : ℕ) : Module.End ℚ_[ℓ] (Tate.PrimeAdic.Rational A (Over.mk s) ℓ)) := by
    intro k hk
    have : IsUnit ((k : ℚ_[ℓ])) := (Nat.cast_ne_zero.mpr hk.ne').isUnit
    simpa using this.map (algebraMap ℚ_[ℓ]
      (Module.End ℚ_[ℓ] (Tate.PrimeAdic.Rational A (Over.mk s) ℓ)))
  exact sub_one_mul_sub_one_eq_zero_of_pow (hunip Ω s hu g) (hunip Ω s hu h)
    (hunit m hm) (hunit n hn) key

end Langlands.AbelianScheme
