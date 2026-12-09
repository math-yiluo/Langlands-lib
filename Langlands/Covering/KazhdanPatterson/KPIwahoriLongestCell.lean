import Langlands.BushnellKutzko.SplitTypeJacquet.StandardReduction
import Langlands.Global.RankinSelberg.TriangularDiagonal
import Langlands.Group.GL.LowerTriangularQuotientCell
import Langlands.Group.GL.PrincipalBlockFactorizationProof

/-! # The integral cell at the longest permutation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open GeneralLinear BushnellKutzko.SplitTypeJacquet
open Global.RankinSelbergGlobal.GaugeDescent
open scoped MatrixGroups

section IwahoriFactorization

variable {F : Type*} [Field F] [ValuativeRel F] {m : ℕ}

local notation "B" => BlockShape.singletons (m + 1)
local notation "O" => Valuation.integer (ValuativeRel.valuation F)
local notation "G" => GeneralLinear (m + 1) F
local notation "K" => Kint F m
local notation "I" => J0 F (blkOf B)

/-- In the upper Iwahori, the lower triangular and upper unipotent factors are integral.
Factor the level-one part after removing an upper triangular lift of the reduction. -/
theorem exists_integral_lowerTriangular_mul_upperUnipotent_of_mem_iwahori
    (k : G) (hk : k ∈ I) :
    ∃ (l : lowerTriangularSubgroup (m + 1) F) (u : upperUnipotent (m + 1) F),
      l.val ∈ K ∧ u.val ∈ K ∧ k = l.val * u.val := by
  let k₀ : K := ⟨k, J0_le_Kint (blkOf B) hk⟩
  let b₀ : K := IntegralReduction.lift O m (red F m k₀)
  have hb₀ : b₀.val ∈ upperTriangularSubgroup (m + 1) F := by
    have hred := (BlockShape.singletons_mem_parabolic_iff _ _).mp
      ((red_mem_parabolic_iff k₀).mpr hk)
    rw [mem_upperTriangularSubgroup_iff]
    intro i j hij
    change (IntegralReduction.lift O m (red F m k₀) : G) i j = 0
    rw [IntegralReduction.lift_apply, hred hij, IntegralReduction.residueSection_zero]
    rfl
  let k₁ := k₀ * b₀⁻¹
  let P := Conductor.principalLevelSubgroup F m 1
  have hk₁ : k₁.val ∈ P :=
    (mem_principalLevel_one_iff _).mpr ⟨k₁.property, by
      change red F m (k₀ * b₀⁻¹) = 1
      rw [map_mul, map_inv]
      change red F m k₀ * (red F m (IntegralReduction.lift O m (red F m k₀)))⁻¹ = 1
      rw [IntegralReduction.reduction_lift, mul_inv_cancel]⟩
  obtain ⟨⟨l, d, u⟩, h⟩ :=
    BlockShape.principalLevelSubgroup_iwahoriProduct_surjective F m B 1 Nat.one_pos ⟨_, hk₁⟩
  have hfac : l.val * d.val * u.val = k₀.val * b₀.val⁻¹ := congrArg Subtype.val h
  have hl : l.val ∈ lowerTriangularSubgroup (m + 1) F :=
    singletons_oppositeUnipotentSubgroup_le_lowerTriangular l.property.2
  have hd : d.val ∈ lowerTriangularSubgroup (m + 1) F :=
    singletons_leviSubgroup_le_lowerTriangular d.property.2
  have hu : u.val ∈ upperUnipotent (m + 1) F := by
    have hh := u.property.2
    rw [BlockShape.singletons_unipotentSubgroup] at hh
    exact hh
  let b : K := ⟨u.val * b₀.val, mul_mem (principalLevel_one_le_Kint u.property.1) b₀.property⟩
  have hb : b.val ∈ upperTriangularSubgroup (m + 1) F :=
    (upperTriangularSubgroup (m + 1) F).mul_mem hu.1 hb₀
  let bO := (IntegralReduction.integralEquiv O m).symm b
  have hbO : bO ∈ upperTriangularSubgroup (m + 1) O := by
    rw [mem_upperTriangularSubgroup_iff] at hb ⊢
    intro i j hij
    apply Subtype.ext
    rw [IntegralReduction.integralEquiv_symm_apply_val]
    exact hb i j hij
  let a : upperTriangularSubgroup (m + 1) O := ⟨bO, hbO⟩
  let t := GroupScheme.GeneralLinear.diagonalMatrixUnits O (triangularDiagonal (m + 1) O a⁻¹)
  let v := triangularUnipotent a⁻¹
  let q : GeneralLinear (m + 1) O →* G :=
    Matrix.GeneralLinearGroup.map (Subring.subtype O)
  have hb' : b.val = q t⁻¹ * q v.val⁻¹ := by
    have h' := congrArg (fun z => q z⁻¹) (triangularUnipotent_mul_diagonal a⁻¹)
    rw [mul_inv_rev, map_mul, Subgroup.coe_inv, inv_inv] at h'
    exact ((congrArg Subtype.val ((IntegralReduction.integralEquiv O m).apply_symm_apply b)).symm).trans
      h'.symm
  have ht : q t⁻¹ ∈ lowerTriangularSubgroup (m + 1) F := by
    rw [map_inv]
    apply (lowerTriangularSubgroup (m + 1) F).inv_mem
    rw [mem_lowerTriangularSubgroup_iff]
    intro i j hij
    rw [Matrix.GeneralLinearGroup.map_apply]
    change (Subring.subtype O) (Matrix.diagonal
      (fun i => (triangularDiagonal (m + 1) O a⁻¹ i : O)) i j) = 0
    rw [Matrix.diagonal_apply_ne _ (ne_of_lt hij), map_zero]
  have hv : q v.val⁻¹ ∈ upperUnipotent (m + 1) F := by
    have hv' := (upperUnipotent (m + 1) O).inv_mem v.property
    exact ⟨fun i j hij => by rw [Matrix.GeneralLinearGroup.map_apply, hv'.1 hij, map_zero],
      fun i => by rw [Matrix.GeneralLinearGroup.map_apply, hv'.2 i, map_one]⟩
  refine ⟨⟨l.val * d.val * q t⁻¹, mul_mem (mul_mem hl hd) ht⟩, ⟨q v.val⁻¹, hv⟩,
    (Kint F m).mul_mem ((Kint F m).mul_mem (principalLevel_one_le_Kint l.property.1)
      (principalLevel_one_le_Kint d.property.1)) ⟨t⁻¹, rfl⟩, ⟨v.val⁻¹, rfl⟩, ?_⟩
  change k = l.val * d.val * q t⁻¹ * q v.val⁻¹
  rw [mul_assoc (l.val * d.val), ← hb']
  change k = l.val * d.val * (u.val * b₀.val)
  rw [← mul_assoc, hfac]
  exact (inv_mul_cancel_right k b₀.val).symm

end IwahoriFactorization

section LongestCell

variable {F : Type*} [Field F] {r : ℕ}

/-- In the lower triangular times upper unipotent cell, the upper unipotent factor
is unique. -/
theorem upperUnipotent_factor_eq_of_lowerTriangular_mul_eq
    {l l' x x' : GeneralLinear r F}
    (hl : l ∈ lowerTriangularSubgroup r F) (hl' : l' ∈ lowerTriangularSubgroup r F)
    (hx : x ∈ upperUnipotent r F) (hx' : x' ∈ upperUnipotent r F)
    (h : l * x = l' * x') : x = x' := by
  have he : x * x'⁻¹ = l⁻¹ * l' := by
    calc
      x * x'⁻¹ = l⁻¹ * (l * x) * x'⁻¹ := by group
      _ = l⁻¹ * l' := by rw [h]; group
  have hlower : x * x'⁻¹ ∈ lowerTriangularSubgroup r F := by
    rw [he]
    exact mul_mem (inv_mem hl) hl'
  have h₁ := eq_one_of_mem_upperUnipotent_of_mem_lowerTriangular
    ((upperUnipotent r F).mul_mem hx (inv_mem hx')) hlower
  exact mul_inv_eq_one.mp h₁

/-- Reversing rows and columns sends an upper triangular matrix to a lower
triangular matrix. -/
theorem weylLong_mul_mem_lowerTriangular_of_mem_upperTriangular
    {g : GeneralLinear r F} (hg : g ∈ upperTriangularSubgroup r F) :
    weylLong r F * g * (weylLong r F)⁻¹ ∈ lowerTriangularSubgroup r F := by
  rw [mem_upperTriangularSubgroup_iff] at hg
  rw [mem_lowerTriangularSubgroup_iff, weylLong_inv]
  intro i j hij
  rw [weylLong_conjugate_entry]
  exact hg _ _ (Fin.rev_lt_rev.mpr hij)

end LongestCell

end Langlands.KazhdanPatterson
