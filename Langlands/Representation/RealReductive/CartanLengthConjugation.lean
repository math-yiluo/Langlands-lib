import Langlands.Algebra.MatrixPositiveLog
import Langlands.Algebra.PositiveInvolutionMatrix
import Langlands.Representation.RealReductive.CartanLengthGeometry
import Langlands.Representation.RealReductive.CartanSubgroupPolar

/-! # Cartan length along a conjugacy class -/

noncomputable section

set_option autoImplicit false

open Langlands.LinearLieGroup Langlands.Shimura NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

local notation "ι" => Fin (Module.finrank ℝ A)
local notation "Mat" => Matrix ι ι ℂ

/-- The faithful left regular representation, with its real orthonormal basis
and entries viewed in `ℂ`. -/
def complexRegularMatrix : A →ₐ[ℝ] Mat :=
  (Algebra.ofId ℝ ℂ).mapMatrix.comp (AlgebraInvolution.regularMatrix R.dagger_isPositive)

local notation "ρ" => R.complexRegularMatrix

private theorem complexRegularMatrix_injective : Function.Injective ρ :=
  (Matrix.map_injective Complex.ofReal_injective).comp
    (AlgebraInvolution.regularMatrix_injective R.dagger_isPositive)

private theorem complexRegularMatrix_dagger (a : A) : ρ (R.dagger a) = star (ρ a) := by
  unfold complexRegularMatrix
  simp only [AlgHom.comp_apply, AlgebraInvolution.regularMatrix_apply_involution]
  ext i j
  simp [AlgHom.mapMatrix_apply]

private theorem complexRegularMatrix_exp (X : R.lieAlgebra) :
    ρ (R.toUnits (R.exp X) : A) = NormedSpace.exp (ρ (X : A)) := by
  rw [R.coe_toUnits_exp]
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ A
  exact map_exp ρ R.complexRegularMatrix.toLinearMap.continuous_of_finiteDimensional _

private theorem complexRegularMatrix_selfAdjoint (X : R.pSpace) : IsSelfAdjoint (ρ (X : A)) := by
  rw [IsSelfAdjoint, ← R.complexRegularMatrix_dagger, R.mem_pSpace.mp X.property]

private def complexRegularMatrixUnit : G →* Matˣ :=
  (Units.map R.complexRegularMatrix.toMonoidHom).comp R.toUnits

local notation "ρG" => R.complexRegularMatrixUnit

private theorem complexRegularMatrix_mem_unitary (k : R.maximalCompact) :
    (ρG (k : G) : Mat) ∈ unitary Mat := by
  apply (ρG (k : G)).isUnit.mem_unitary_iff_star_mul_self.mpr
  change star (ρ (R.toUnits (k : G) : A)) * ρ (R.toUnits (k : G) : A) = 1
  rw [← R.complexRegularMatrix_dagger, ← map_mul, ← map_one ρ]
  congr 1
  exact (R.mem_maximalCompact_iff_dagger_mul_self (k : G)).mp k.property

private theorem norm_le_norm_units_conj {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (b x : (Matrix n n ℂ)ˣ) [IsStarNormal (b : Matrix n n ℂ)] :
    ‖(b : Matrix n n ℂ)‖ ≤ ‖(↑(x⁻¹ * b * x) : Matrix n n ℂ)‖ := by
  have he : spectralRadius ℂ (↑(x⁻¹ * b * x) : Matrix n n ℂ) = spectralRadius ℂ (b : Matrix n n ℂ) := by
    simp only [spectralRadius_eq_of_unital, Units.val_mul, spectrum.units_conjugate']
  have hb := spectralRadius_le_nnnorm (𝕜 := ℂ) (↑(x⁻¹ * b * x) : Matrix n n ℂ)
  rw [he, IsStarNormal.spectralRadius_eq_nnnorm] at hb
  exact_mod_cast hb

private theorem norm_exp_le_exp_iff {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {a : Matrix n n ℂ} (ha : IsSelfAdjoint a) (r : ℝ) :
    ‖NormedSpace.exp a‖ ≤ Real.exp r ↔ ∀ t ∈ spectrum ℝ a, t ≤ r := by
  rw [← CFC.real_exp_eq_normedSpace_exp ha,
    norm_cfc_le_iff Real.exp a (Real.exp_nonneg r) Real.continuous_exp.continuousOn ha]
  simp only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]

private theorem norm_le_of_signed_exp_norm_le {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {a : Matrix n n ℂ} (ha : IsSelfAdjoint a) {r : ℝ} (hr : 0 ≤ r)
    (hp : ‖NormedSpace.exp a‖ ≤ Real.exp r) (hn : ‖NormedSpace.exp (-a)‖ ≤ Real.exp r) : ‖a‖ ≤ r := by
  rw [← cfc_id ℝ a ha]
  apply norm_cfc_le hr
  intro t ht
  have ht' : -t ∈ spectrum ℝ (-a) := by
    rw [← spectrum.neg_eq]
    simpa using ht
  rw [id_eq, Real.norm_eq_abs, abs_le]
  exact ⟨neg_le.mp ((norm_exp_le_exp_iff ha.neg r).mp hn (-t) ht'),
    (norm_exp_le_exp_iff ha r).mp hp t ht⟩

private theorem exists_matrix_norm_comparison :
    ∃ C : ℝ, 0 < C ∧ ∃ D : ℝ, 0 < D ∧ ∀ X : R.pSpace,
      ‖ρ (X : A)‖ ≤ C * R.cartanLength (R.exp (X : R.lieAlgebra)) ∧
      R.cartanLength (R.exp (X : R.lieAlgebra)) ≤ D * ‖ρ (X : A)‖ := by
  obtain ⟨C, hC, hLength⟩ := R.exists_norm_le_mul_cartanLength_exp
    (ContinuousLinearMap.id ℝ R.pSpace) Function.injective_id
  let E := (R.complexRegularMatrix.toLinearMap.comp
    (R.lieAlgebra.toSubmodule.subtype.comp R.pSpace.subtype)).toContinuousLinearMap
  let L := R.complexRegularMatrix.toLinearMap.leftInverse.toContinuousLinearMap
  let T := ((LinearMap.trace ℝ A).comp (Algebra.lmul ℝ A).toLinearMap).toContinuousLinearMap
  obtain ⟨a, ha, hE⟩ := E.bound
  obtain ⟨b, hb, hL⟩ := L.bound
  obtain ⟨c, hc, hT⟩ := T.bound
  refine ⟨a * C, mul_pos ha hC, Real.sqrt c * b, mul_pos (Real.sqrt_pos.2 hc) hb,
    fun X => ⟨?_, ?_⟩⟩
  · calc
      ‖ρ (X : A)‖ = ‖E X‖ := rfl
      _ ≤ a * ‖X‖ := hE X
      _ ≤ (a * C) * R.cartanLength (R.exp (X : R.lieAlgebra)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hLength X) ha.le
  · have hLX : L (ρ (X : A)) = (X : A) :=
      LinearMap.leftInverse_apply_of_inj
        (LinearMap.ker_eq_bot.mpr R.complexRegularMatrix_injective) (X : A)
    have hXbound := hL (ρ (X : A))
    rw [hLX] at hXbound
    rw [show R.exp (X : R.lieAlgebra) = R.cartanMap (1, X) by simp,
      R.cartanLength_cartanMap, R.mem_pSpace.mp X.property]
    change Real.sqrt (T ((X : A) * (X : A))) ≤ _
    calc
      _ ≤ Real.sqrt (c * ‖(X : A)‖ ^ 2) := by
        apply Real.sqrt_le_sqrt
        calc
          T ((X : A) * (X : A)) ≤ ‖T ((X : A) * (X : A))‖ := le_abs_self _
          _ ≤ c * ‖(X : A) * (X : A)‖ := hT _
          _ ≤ c * ‖(X : A)‖ ^ 2 := by
            rw [sq]
            exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) hc.le
      _ = Real.sqrt c * ‖(X : A)‖ := by rw [Real.sqrt_mul hc.le, Real.sqrt_sq (norm_nonneg _)]
      _ ≤ (Real.sqrt c * b) * ‖ρ (X : A)‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hXbound (Real.sqrt_nonneg _)

private theorem matrix_norm_polar (k : R.maximalCompact) (X : R.pSpace) :
    ‖(ρG ((k : G) * R.exp (X : R.lieAlgebra)) : Mat)‖ = ‖NormedSpace.exp (ρ (X : A))‖ ∧
    ‖(ρG ((k : G) * R.exp (X : R.lieAlgebra))⁻¹ : Mat)‖ = ‖NormedSpace.exp (-ρ (X : A))‖ := by
  constructor
  · rw [map_mul, Units.val_mul, CStarRing.norm_mem_unitary_mul _ (R.complexRegularMatrix_mem_unitary k)]
    exact congrArg norm (R.complexRegularMatrix_exp X)
  · rw [mul_inv_rev, map_mul, Units.val_mul, ← Subgroup.coe_inv,
      CStarRing.norm_mul_mem_unitary _ (R.complexRegularMatrix_mem_unitary k⁻¹)]
    change ‖ρ (R.toUnits (R.exp (X : R.lieAlgebra))⁻¹ : A)‖ = _
    rw [← R.exp_neg, R.complexRegularMatrix_exp]
    change ‖NormedSpace.exp (ρ (-(X : A)))‖ = _
    rw [map_neg]

/-- The Cartan length at a point of a θ-stable Cartan is bounded, up to a constant
depending only on the group, by the length at every conjugate of that point. -/
theorem exists_cartanLength_le_mul_cartanLength_conj :
    ∃ L : ℝ, 0 < L ∧ ∀ (𝔥 : LieSubalgebra ℝ R.lieAlgebra), R.IsThetaStableCartan 𝔥 →
      ∀ (s : R.cartanSubgroup 𝔥) (x : G),
        1 + R.cartanLength (s : G) ≤ L * (1 + R.cartanLength (x⁻¹ * (s : G) * x)) := by
  let ⟨e, he⟩ := (cartanDecomposition A G R).1
  obtain ⟨C, hC, D, hD, hComp⟩ := R.exists_matrix_norm_comparison
  obtain (_ | hNontrivial) := subsingleton_or_nontrivial A
  · have hz (g : G) : R.cartanLength g = 0 := by
      rw [← e.apply_symm_apply g, he, R.cartanLength_cartanMap]
      rw [Subsingleton.elim ((((e.symm g).2 : R.lieAlgebra) : A)) 0]
      simp
    exact ⟨1, zero_lt_one, fun _ _ _ _ => by simp [hz]⟩
  let : Nonempty ι := ⟨⟨0, Module.finrank_pos⟩⟩
  refine ⟨max 1 (D * C), lt_of_lt_of_le zero_lt_one (le_max_left ..), fun 𝔥 h𝔥 s x => ?_⟩
  obtain ⟨p, hp⟩ := R.exists_cartanSubgroupPolar h𝔥
  let t := (p.symm s).1
  let X : R.pSpace := ⟨(p.symm s).2, (p.symm s).2.property.2.1⟩
  let k : R.maximalCompact := ⟨t, t.property.2⟩
  have hs : (s : G) = (k : G) * R.exp (X : R.lieAlgebra) := by
    simpa only [p.apply_symm_apply] using hp (p.symm s).1 (p.symm s).2
  let y := x⁻¹ * (s : G) * x
  let l := (e.symm y).1
  let Y := (e.symm y).2
  have hy : y = (l : G) * R.exp (Y : R.lieAlgebra) := by
    rw [← R.cartanMap_apply l Y, ← he]
    exact (e.apply_symm_apply y).symm
  have hlen (a : R.maximalCompact) (Z : R.pSpace) :
      R.cartanLength ((a : G) * R.exp (Z : R.lieAlgebra)) = R.cartanLength (R.exp (Z : R.lieAlgebra)) := by
    simpa using R.cartanLength_mul_exp_mul a 1 Z
  have hcomm : Commute (ρG (k : G) : Mat) (NormedSpace.exp (ρ (X : A))) := by
    have hc := (R.adjoint_eq_self_iff_commute (k : G) (X : R.lieAlgebra)).mp
      ((R.mem_cartanSubgroup.mp t.property.1) (X : R.lieAlgebra) (p.symm s).2.property.1)
    exact (hc.map ρ).exp_right
  have hNormal : IsStarNormal (ρG (s : G) : Mat) := by
    rw [hs, map_mul, Units.val_mul]
    change IsStarNormal ((ρG (k : G) : Mat) * ρ (R.toUnits (R.exp (X : R.lieAlgebra)) : A))
    rw [R.complexRegularMatrix_exp]
    have hU := R.complexRegularMatrix_mem_unitary k
    let b := NormedSpace.exp (ρ (X : A))
    let u : Mat := ρG (k : G)
    have hB : star b = b := (R.complexRegularMatrix_selfAdjoint X).exp.star_eq
    have hUb : Commute u b := hcomm
    refine ⟨?_⟩
    change star (u * b) * (u * b) = (u * b) * star (u * b)
    have hu : star u * u = 1 := Unitary.star_mul_self_of_mem hU
    have hu' : u * star u = 1 := Unitary.mul_star_self_of_mem hU
    simp only [star_mul, hB]
    calc
      b * star u * (u * b) = b * b := by rw [mul_assoc, ← mul_assoc (star u), hu, one_mul]
      _ = (u * b) * (b * star u) := by
        symm
        rw [hUb.eq, mul_assoc b u, ← mul_assoc u, hUb.eq, mul_assoc b u, hu', mul_one]
  have hNorm := norm_le_norm_units_conj (ρG (s : G)) (ρG x)
  have hNormInv := norm_le_norm_units_conj (ρG (s : G))⁻¹ (ρG x)
  have hYP : ‖NormedSpace.exp (ρ (Y : A))‖ ≤ Real.exp ‖ρ (Y : A)‖ :=
    (norm_exp_le_exp_iff (R.complexRegularMatrix_selfAdjoint Y) _).mpr fun t ht =>
      (le_abs_self t).trans (spectrum.norm_le_norm_of_mem ht)
  have hYN : ‖NormedSpace.exp (-ρ (Y : A))‖ ≤ Real.exp ‖ρ (Y : A)‖ := by
    rw [← norm_neg (ρ (Y : A))]
    exact (norm_exp_le_exp_iff (R.complexRegularMatrix_selfAdjoint Y).neg _).mpr fun t ht =>
      (le_abs_self t).trans (spectrum.norm_le_norm_of_mem ht)
  have hNorm' : ‖(ρG (s : G) : Mat)‖ ≤ ‖(ρG y : Mat)‖ := by
    simpa only [y, map_mul, map_inv] using hNorm
  have hNormInv' : ‖(ρG ((s : G)⁻¹) : Mat)‖ ≤ ‖(ρG y⁻¹ : Mat)‖ := by
    simpa only [y, mul_inv_rev, inv_inv, mul_assoc, map_mul, map_inv] using hNormInv
  rw [hs, hy, (R.matrix_norm_polar k X).1, (R.matrix_norm_polar l Y).1] at hNorm'
  rw [hs, hy, (R.matrix_norm_polar k X).2, (R.matrix_norm_polar l Y).2] at hNormInv'
  have hXY := norm_le_of_signed_exp_norm_le (R.complexRegularMatrix_selfAdjoint X) (norm_nonneg _)
    (hNorm'.trans hYP) (hNormInv'.trans hYN)
  have hBound : R.cartanLength (R.exp (X : R.lieAlgebra)) ≤
      (D * C) * R.cartanLength (R.exp (Y : R.lieAlgebra)) := by
    rw [mul_assoc]
    exact (hComp X).2.trans (mul_le_mul_of_nonneg_left (hXY.trans (hComp Y).1) hD.le)
  change 1 + R.cartanLength (s : G) ≤ _ * (1 + R.cartanLength y)
  rw [hs, hy, hlen, hlen]
  calc
    _ ≤ 1 + (D * C) * R.cartanLength (R.exp (Y : R.lieAlgebra)) := add_le_add_right hBound 1
    _ ≤ max 1 (D * C) + max 1 (D * C) * R.cartanLength (R.exp (Y : R.lieAlgebra)) :=
      add_le_add (le_max_left ..) (mul_le_mul_of_nonneg_right (le_max_right ..) (R.cartanLength_nonneg _))
    _ = _ := by ring

end Langlands.RealReductive.RealReductiveGroup
