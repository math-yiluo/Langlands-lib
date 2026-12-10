import Langlands.BaseChange.RegularElementaryDoubleCoset
import Langlands.Representation.Jacquet.DiagonalIwahoriContraction

/-! # Regular support of contracting principal-level double cosets -/

noncomputable section

set_option autoImplicit false

namespace Langlands.GeneralLinear.Iwasawa

open Langlands.Conductor Langlands.Unramified Langlands.Jacquet Langlands.BaseChange
open Matrix

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology

variable {p r : ℕ} [Fact p.Prime] (F : PadicField p)

/-- Every element of the first principal congruence double coset of a positive power
of a strictly ordered torus element has separable characteristic polynomial. -/
theorem charpoly_separable_of_mem_principalLevel_torus_pow (π : F.Carrierˣ)
    (hπ : F.canonicalTopologicalData.ord (π : F.Carrier) = 1)
    (ν : Fin (r + 1) → ℤ) (hν : StrictAnti ν) {m : ℕ} (hm : 0 < m)
    {x : GeneralLinear (r + 1) F.Carrier}
    (hx : x ∈ DoubleCoset.doubleCoset (torus π ν ^ m)
      (principalLevelSubgroup F.Carrier r 1 : Set _) (principalLevelSubgroup F.Carrier r 1 : Set _)) :
    x.val.charpoly.Separable := by
  let μ : Fin (r + 1) → ℤ := fun i => ν i * (m : ℤ)
  have hμ : StrictAnti μ := fun _ _ hij =>
    mul_lt_mul_of_pos_right (hν hij) (Int.natCast_pos.mpr hm)
  have hpow : torus π ν ^ m = torus π μ := by
    rw [torus, torus, ← map_pow]
    congr 1
    funext i
    simpa only [μ, zpow_natCast, Pi.pow_apply] using (zpow_mul π (ν i) (m : ℤ)).symm
  rw [hpow] at hx
  have hle : principalLevelSubgroup F.Carrier r 1 ≤
      (regularElementaryCompactOpenSubgroup F r).toSubgroup :=
    (BlockShape.singletons (r + 1)).principalLevel_le_leviCongruenceSubgroup F.Carrier
  obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hx
  have hc : k₁ * torus π μ * k₂ ∈ DoubleCoset.doubleCoset (torus π μ)
      ((regularElementaryCompactOpenSubgroup F r).toSubgroup : Set _)
      ((regularElementaryCompactOpenSubgroup F r).toSubgroup : Set _) :=
    DoubleCoset.mem_doubleCoset.mpr ⟨k₁, hle hk₁, k₂, hle hk₂, rfl⟩
  rw [regularElementary_doubleCoset_eq_twistedDiagonalSaturation F
    (1 : F.Carrier ≃ₐ[Padic p] F.Carrier) π hπ μ hμ] at hc
  obtain ⟨k, _, a, ha, heq⟩ := hc
  rw [← heq, entrywiseAut_one_apply]
  rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv, Matrix.charpoly_units_conj',
    diagonalUnits_val, Matrix.charpoly_diagonal,
    Polynomial.separable_prod_X_sub_C_iff]
  have hval := (mem_elementaryDiagonalTuples_iff F π hπ μ a).mp ha
  intro i j hij
  exact hμ.injective ((hval i).symm.trans
    ((congrArg F.canonicalTopologicalData.ord hij).trans (hval j)))

/-- The torus element of a strictly decreasing weight satisfies the Iwahori contraction
conditions for the singleton blocks at any positive principal congruence level. -/
theorem isIwahoriContraction_torus_principalLevel (π : F.Carrierˣ)
    (hπ : IsUniformizingElement (ValuativeRel.valuation F.Carrier) π)
    (ν : Fin (r + 1) → ℤ) (hν : StrictAnti ν) (a : ℕ) (ha : 0 < a) :
    IsIwahoriContraction (principalLevelOpenSubgroup F.Carrier r a)
      ((BlockShape.singletons (r + 1)).unipotentSubgroup F.Carrier)
      ((BlockShape.singletons (r + 1)).leviSubgroup F.Carrier)
      ((BlockShape.singletons (r + 1)).oppositeUnipotentSubgroup F.Carrier)
      (torus π ν) := by
  have hcoord (i : Fin (r + 1)) : (BlockShape.singletons (r + 1)).coordinateBlock i = i := by
    have hi : (BlockShape.singletons (r + 1)).index i (0 : Fin 1) = i :=
      BlockShape.singletons_index i 0
    exact (congrArg (BlockShape.singletons (r + 1)).coordinateBlock hi).symm.trans
      ((BlockShape.singletons (r + 1)).coordinateBlock_index_eq i (0 : Fin 1))
  apply diagonalIwahoriContraction (BlockShape.singletons (r + 1)) (fun i => π ^ ν i) _ _ a ha
  · intro i j hij
    rw [hcoord, hcoord] at hij
    rw [hij]
  · intro i j hij
    rw [hcoord, hcoord] at hij
    simp only [Units.val_zpow_eq_zpow_val, map_zpow₀]
    exact zpow_right_strictAnti₀ (valuation_pos _ π) hπ.1 (hν hij)

end Langlands.GeneralLinear.Iwasawa
