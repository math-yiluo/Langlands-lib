import Langlands.Algebra.LocalDivisionLattices
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Artinian.Module

/-! # Integral matrices over a local division algebra with invertible reduction

Let `K` be a nonarchimedean local field, `D` a finite-dimensional central division algebra over
`K`, `v` its reduced-norm valuation, `𝒪 = {x | v x ≤ 1}` its valuation ring and `k_D` the residue
division ring `𝒪 / {x | v x < 1}`. A square matrix `x` with entries in `𝒪` whose reduction
`x̄` modulo the maximal ideal is invertible over `k_D` is invertible over `𝒪`
(`isUnit_of_isUnit_map_residueMap`).

The key step (`exists_valuation_le_vecMul`) is that the row operation `w ↦ w x` does not
decrease the largest valuation of the entries of a row vector `w` with entries in `D`: after
dividing `w` on the left by an entry of largest valuation, `w` becomes integral with an entry
`1`, so its reduction is nonzero and `w̄ x̄ ≠ 0`. Hence `x` is right-regular in the Artinian ring
of matrices over `D`, so a unit there, and the rows of its inverse, mapped by `x` to rows of the
identity, are integral.
-/

noncomputable section

open Matrix ValuativeRel

namespace Langlands.CentralDivision

universe u

variable (K D : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [DivisionRing D] [Algebra K D]
  [FiniteDimensional K D] [Algebra.IsCentral K D]

/-- The valuation ring `{x | v x ≤ 1}` of the reduced-norm valuation `v` of `D`. -/
abbrev integers : Subring D := (localReducedNormValuation K D).integer

/-- The residue division ring of the reduced-norm valuation of `D`. -/
abbrev residue : Type u := DivisionValuation.Residue (localReducedNormValuation K D)

/-- The reduction map from the valuation ring of `D` to its residue division ring. -/
abbrev residueMap : integers K D →+* residue K D :=
  DivisionValuation.reduction (localReducedNormValuation K D)

variable {K D}

theorem residueMap_eq_zero_iff (x : integers K D) :
    residueMap K D x = 0 ↔ localReducedNormValuation K D (x : D) < 1 :=
  DivisionValuation.reduction_eq_zero_iff _ x

theorem residueMap_surjective : Function.Surjective (residueMap K D) :=
  DivisionValuation.reduction_surjective _

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- A row vector killed by an invertible matrix is zero. -/
theorem eq_zero_of_vecMul_eq_zero_of_isUnit {R : Type*} [Ring R] {x : Matrix m m R}
    (hx : IsUnit x) {w : m → R} (hw : w ᵥ* x = 0) : w = 0 := by
  obtain ⟨u, rfl⟩ := hx
  calc w = w ᵥ* ((u : Matrix m m R) * ↑u⁻¹) := by rw [Units.mul_inv, vecMul_one]
    _ = 0 := by rw [← vecMul_vecMul, hw, zero_vecMul]

/-- **Row vectors keep their largest valuation.** If `x` has entries in `𝒪` and invertible
reduction, then for every row vector `w` and index `i` some entry of `w x` has valuation at least
`v (w i)`. -/
theorem exists_valuation_le_vecMul (x : Matrix m m (integers K D))
    (hx : IsUnit (x.map (residueMap K D))) (w : m → D) (i : m) :
    ∃ j, localReducedNormValuation K D (w i) ≤
      localReducedNormValuation K D ((w ᵥ* x.map Subtype.val) j) := by
  set v := localReducedNormValuation K D
  have : Nonempty m := ⟨i⟩
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun k => v (w k)
  by_cases h0 : w i₀ = 0
  · refine ⟨i, ?_⟩
    have := hi₀ i
    rw [h0, map_zero] at this
    exact this.trans zero_le
  by_contra hcon
  push Not at hcon
  have hv0 : v (w i₀) ≠ 0 := (Valuation.ne_zero_iff v).mpr h0
  -- the normalized row `c w` with `c = (w i₀)⁻¹`
  set c := (w i₀)⁻¹
  have hint : ∀ k, v (c * w k) ≤ 1 := by
    intro k
    rw [map_mul, map_inv₀]
    exact (inv_mul_le_one₀ (zero_lt_iff.mpr hv0)).mpr (hi₀ k)
  let w' : m → integers K D := fun k => ⟨c * w k, hint k⟩
  have hw'i₀ : w' i₀ = 1 := Subtype.ext (by simp [w', c, inv_mul_cancel₀ h0])
  have hval : ∀ j, ((w' ᵥ* x) j : D) = c * (w ᵥ* x.map Subtype.val) j := by
    intro j
    have := RingHom.map_vecMul (integers K D).subtype x w' j
    simp only [Subring.coe_subtype] at this
    rw [this]
    change ((fun k => c * w k) ᵥ* x.map Subtype.val) j = _
    rw [show (fun k => c * w k) = c • w from rfl, smul_vecMul]
    rfl
  have hred : (residueMap K D ∘ w') ᵥ* x.map (residueMap K D) = 0 := by
    funext j
    rw [← RingHom.map_vecMul, Pi.zero_apply, residueMap_eq_zero_iff, hval, map_mul, map_inv₀]
    exact (inv_mul_lt_one₀ (zero_lt_iff.mpr hv0)).mpr ((hcon j).trans_le (hi₀ i))
  have h1 : (residueMap K D ∘ w') i₀ = 0 :=
    congrFun (eq_zero_of_vecMul_eq_zero_of_isUnit hx hred) i₀
  rw [Function.comp_apply, hw'i₀, map_one] at h1
  exact one_ne_zero h1

/-- **Invertibility from the reduction.** A matrix with entries in the valuation ring `𝒪` of
`D` whose reduction modulo the maximal ideal is invertible is invertible over `𝒪`. -/
theorem isUnit_of_isUnit_map_residueMap (x : Matrix m m (integers K D))
    (hx : IsUnit (x.map (residueMap K D))) : IsUnit x := by
  set v := localReducedNormValuation K D
  set X := x.map Subtype.val
  -- `X` is a unit of `M_m(D)`.
  have hX : IsUnit X := by
    rw [IsArtinianRing.isUnit_iff_isRightRegular, isRightRegular_iff_vecMul_injective]
    intro w w' hww'
    have hd : (w - w') ᵥ* X = 0 := by
      rw [sub_vecMul]
      exact sub_eq_zero.mpr hww'
    funext i
    obtain ⟨j, hj⟩ := exists_valuation_le_vecMul x hx (w - w') i
    rw [hd, Pi.zero_apply, map_zero, le_zero_iff, Valuation.zero_iff, Pi.sub_apply,
      sub_eq_zero] at hj
    exact hj
  obtain ⟨U, hU⟩ := hX
  set Y : Matrix m m D := ↑U⁻¹
  have hYX : Y * X = 1 := by rw [← hU]; exact U.inv_mul
  have hXY : X * Y = 1 := by rw [← hU]; exact U.mul_inv
  -- the entries of `Y` are integral
  have hYint : ∀ i k, v (Y i k) ≤ 1 := by
    intro i k
    obtain ⟨j, hj⟩ := exists_valuation_le_vecMul x hx (Y i) k
    have hrow : (Y i ᵥ* X) j = (1 : Matrix m m D) i j := by
      rw [← hYX, mul_apply]
      rfl
    rw [hrow, one_apply] at hj
    refine hj.trans ?_
    split_ifs
    · exact (map_one v).le
    · rw [map_zero]
      exact zero_le
  let y : Matrix m m (integers K D) := Matrix.of fun i k => ⟨Y i k, hYint i k⟩
  have hymap : y.map Subtype.val = Y := by ext i k; rfl
  have hinj := Matrix.map_injective (m := m) (n := m) (Subtype.val_injective (p := (· ∈ integers K D)))
  have hmul : ∀ a b : Matrix m m (integers K D),
      (a * b).map Subtype.val = a.map Subtype.val * b.map Subtype.val :=
    fun a b => Matrix.map_mul (f := (integers K D).subtype)
  refine ⟨⟨x, y, hinj ?_, hinj ?_⟩, rfl⟩
  · change (x * y).map Subtype.val = (1 : Matrix m m (integers K D)).map Subtype.val
    rw [hmul, hymap, Matrix.map_one _ rfl rfl]
    exact hXY
  · change (y * x).map Subtype.val = (1 : Matrix m m (integers K D)).map Subtype.val
    rw [hmul, hymap, Matrix.map_one _ rfl rfl]
    exact hYX

end Langlands.CentralDivision
