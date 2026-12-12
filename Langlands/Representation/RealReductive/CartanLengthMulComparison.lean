import Langlands.Representation.RealReductive.CartanLengthConjugation

/-!
# The Cartan length under translations

For a linear real reductive group, the Cartan length `σ` changes at most by a factor under right
translation: there is `L > 0` with `1 + σ(x) ≤ L (1 + σ(x h)) (1 + σ(h))` for all `x, h ∈ G`
(`exists_one_add_cartanLength_le_mul`). This is a weak form of the subadditivity
`σ(x y) ≤ σ(x) + σ(y)` of Harish-Chandra (1975, §10, Lemma 1 (6), printed p. 130). Since
`σ(g⁻¹) = σ(g)` (`cartanLength_inv`), the same holds for left translation
(`exists_one_add_cartanLength_le_mul_left`).

The proof writes `g = k exp X` in the Cartan decomposition and measures `g` by the operator norms
of `g` and `g⁻¹` in the faithful matrix representation used for the Cartan length; these norms are
`‖exp X‖` and `‖exp (-X)‖`, they are submultiplicative, and `‖X‖` is comparable to `σ(exp X)`.
-/

noncomputable section

set_option autoImplicit false

open Langlands.LinearLieGroup Langlands.Shimura NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Langlands.RealReductive.RealReductiveGroup

open private complexRegularMatrixUnit complexRegularMatrix_selfAdjoint
  exists_matrix_norm_comparison matrix_norm_polar norm_exp_le_exp_iff
  norm_le_of_signed_exp_norm_le from Langlands.Representation.RealReductive.CartanLengthConjugation

universe u v

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G)

local notation "Mat" => Matrix (Fin (Module.finrank ℝ A)) (Fin (Module.finrank ℝ A)) ℂ
local notation "ρ" => R.complexRegularMatrix
local notation "ρG" => complexRegularMatrixUnit R

/-- **The Cartan length under right translation**: `1 + σ(x) ≤ L (1 + σ(x h)) (1 + σ(h))`. -/
theorem exists_one_add_cartanLength_le_mul :
    ∃ L : ℝ, 0 < L ∧ ∀ x h : G,
      1 + R.cartanLength x ≤ L * ((1 + R.cartanLength (x * h)) * (1 + R.cartanLength h)) := by
  let ⟨e, he⟩ := (cartanDecomposition A G R).1
  obtain ⟨C, hC, D, hD, hComp⟩ := exists_matrix_norm_comparison R
  obtain (_ | hNontrivial) := subsingleton_or_nontrivial A
  · have hz (g : G) : R.cartanLength g = 0 := by
      rw [← e.apply_symm_apply g, he, R.cartanLength_cartanMap]
      rw [Subsingleton.elim ((((e.symm g).2 : R.lieAlgebra) : A)) 0]
      simp
    exact ⟨1, zero_lt_one, fun x h => by simp [hz]⟩
  let : Nonempty (Fin (Module.finrank ℝ A)) := ⟨⟨0, Module.finrank_pos⟩⟩
  have hpolar (g : G) : ∃ (k : R.maximalCompact) (X : R.pSpace),
      g = (k : G) * R.exp (X : R.lieAlgebra) := by
    refine ⟨(e.symm g).1, (e.symm g).2, ?_⟩
    rw [← R.cartanMap_apply, ← he]
    exact (e.apply_symm_apply g).symm
  have hlen (a : R.maximalCompact) (Z : R.pSpace) :
      R.cartanLength ((a : G) * R.exp (Z : R.lieAlgebra)) =
        R.cartanLength (R.exp (Z : R.lieAlgebra)) := by
    simpa using R.cartanLength_mul_exp_mul a 1 Z
  have hP (Y : R.pSpace) : ‖NormedSpace.exp (ρ (Y : A))‖ ≤ Real.exp ‖ρ (Y : A)‖ :=
    (norm_exp_le_exp_iff (complexRegularMatrix_selfAdjoint R Y) _).mpr fun t ht =>
      (le_abs_self t).trans (spectrum.norm_le_norm_of_mem ht)
  have hN (Y : R.pSpace) : ‖NormedSpace.exp (-ρ (Y : A))‖ ≤ Real.exp ‖ρ (Y : A)‖ := by
    rw [← norm_neg (ρ (Y : A))]
    exact (norm_exp_le_exp_iff (complexRegularMatrix_selfAdjoint R Y).neg _).mpr fun t ht =>
      (le_abs_self t).trans (spectrum.norm_le_norm_of_mem ht)
  -- the norms of `g` and `g⁻¹` are bounded by `exp ‖X‖` for `g = k exp X`
  have hgn (g : G) : ∃ X : R.pSpace, R.cartanLength g = R.cartanLength (R.exp (X : R.lieAlgebra)) ∧
      ‖(ρG g : Mat)‖ = ‖NormedSpace.exp (ρ (X : A))‖ ∧
      ‖(ρG g⁻¹ : Mat)‖ = ‖NormedSpace.exp (-ρ (X : A))‖ := by
    obtain ⟨k, X, rfl⟩ := hpolar g
    exact ⟨X, hlen k X, (matrix_norm_polar R k X).1, (matrix_norm_polar R k X).2⟩
  refine ⟨max 1 (D * C), lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun x h => ?_⟩
  obtain ⟨X₁, hσ₁, hn₁, hi₁⟩ := hgn x
  obtain ⟨X₂, hσ₂, hn₂, hi₂⟩ := hgn (x * h)
  obtain ⟨X₃, hσ₃, hn₃, hi₃⟩ := hgn h
  set r := ‖ρ (X₂ : A)‖ + ‖ρ (X₃ : A)‖ with hr
  have hpos : ‖NormedSpace.exp (ρ (X₁ : A))‖ ≤ Real.exp r := by
    rw [← hn₁, hr, Real.exp_add]
    have hx : x = (x * h) * h⁻¹ := by group
    calc ‖(ρG x : Mat)‖ = ‖(ρG (x * h) : Mat) * (ρG h⁻¹ : Mat)‖ := by
          rw [← Units.val_mul, ← map_mul, ← hx]
      _ ≤ ‖(ρG (x * h) : Mat)‖ * ‖(ρG h⁻¹ : Mat)‖ := norm_mul_le _ _
      _ ≤ Real.exp ‖ρ (X₂ : A)‖ * Real.exp ‖ρ (X₃ : A)‖ := by
          rw [hn₂, hi₃]
          exact mul_le_mul (hP X₂) (hN X₃) (norm_nonneg _) (Real.exp_pos _).le
  have hneg : ‖NormedSpace.exp (-ρ (X₁ : A))‖ ≤ Real.exp r := by
    rw [← hi₁, hr, Real.exp_add, mul_comm]
    have hx : x⁻¹ = h * (x * h)⁻¹ := by group
    calc ‖(ρG x⁻¹ : Mat)‖ = ‖(ρG h : Mat) * (ρG (x * h)⁻¹ : Mat)‖ := by
          rw [← Units.val_mul, ← map_mul, ← hx]
      _ ≤ ‖(ρG h : Mat)‖ * ‖(ρG (x * h)⁻¹ : Mat)‖ := norm_mul_le _ _
      _ ≤ Real.exp ‖ρ (X₃ : A)‖ * Real.exp ‖ρ (X₂ : A)‖ := by
          rw [hn₃, hi₂]
          exact mul_le_mul (hP X₃) (hN X₂) (norm_nonneg _) (Real.exp_pos _).le
  have hX₁ : ‖ρ (X₁ : A)‖ ≤ r :=
    norm_le_of_signed_exp_norm_le (complexRegularMatrix_selfAdjoint R X₁)
      (add_nonneg (norm_nonneg _) (norm_nonneg _)) hpos hneg
  have hσ : R.cartanLength x ≤ (D * C) * (R.cartanLength (x * h) + R.cartanLength h) := by
    rw [hσ₁, hσ₂, hσ₃, mul_assoc, mul_add]
    refine (hComp X₁).2.trans (mul_le_mul_of_nonneg_left ?_ hD.le)
    rw [← mul_add]
    exact hX₁.trans (add_le_add (hComp X₂).1 (hComp X₃).1) |>.trans_eq (by ring)
  have h1 := R.cartanLength_nonneg (x * h)
  have h2 := R.cartanLength_nonneg h
  have hM1 : (1 : ℝ) ≤ max 1 (D * C) := le_max_left _ _
  have hM2 : D * C ≤ max 1 (D * C) := le_max_right _ _
  nlinarith [mul_nonneg h1 h2, mul_le_mul_of_nonneg_right hM2 (add_nonneg h1 h2),
    mul_nonneg (sub_nonneg.2 hM1) (mul_nonneg h1 h2)]

/-- The Cartan length is invariant under inversion: `σ(g⁻¹) = σ(g)`. -/
theorem cartanLength_inv (g : G) : R.cartanLength g⁻¹ = R.cartanLength g := by
  let ⟨e, he⟩ := (cartanDecomposition A G R).1
  have hg : g = (e.symm g).1 * R.exp ((e.symm g).2 : R.lieAlgebra) := by
    rw [← R.cartanMap_apply, ← he]
    exact (e.apply_symm_apply g).symm
  set k := (e.symm g).1
  set X := (e.symm g).2
  have hX : (-X : R.pSpace) = ⟨-(X : R.lieAlgebra), by simp⟩ := rfl
  have hinv : g⁻¹ = ((1 : R.maximalCompact) : G) * R.exp ((-X : R.pSpace) : R.lieAlgebra) *
      ((k⁻¹ : R.maximalCompact) : G) := by
    rw [hg]
    simp [R.exp_neg, mul_inv_rev]
  have hgk : g = (k : G) * R.exp (X : R.lieAlgebra) * ((1 : R.maximalCompact) : G) := by
    rw [hg]
    simp
  rw [hinv, R.cartanLength_mul_exp_mul, hgk, R.cartanLength_mul_exp_mul]
  have e1 : R.exp ((-X : R.pSpace) : R.lieAlgebra) = R.cartanMap (1, -X) := by simp
  have e2 : R.exp (X : R.lieAlgebra) = R.cartanMap (1, X) := by simp
  rw [e1, e2, R.cartanLength_cartanMap, R.cartanLength_cartanMap]
  congr 3
  simp [map_neg]

/-- **The Cartan length under left translation**: `1 + σ(x) ≤ L (1 + σ(h x)) (1 + σ(h))`. -/
theorem exists_one_add_cartanLength_le_mul_left :
    ∃ L : ℝ, 0 < L ∧ ∀ x h : G,
      1 + R.cartanLength x ≤ L * ((1 + R.cartanLength (h * x)) * (1 + R.cartanLength h)) := by
  obtain ⟨L, hL, hle⟩ := R.exists_one_add_cartanLength_le_mul
  refine ⟨L, hL, fun x h => ?_⟩
  have := hle x⁻¹ h⁻¹
  rwa [← mul_inv_rev, R.cartanLength_inv, R.cartanLength_inv, R.cartanLength_inv] at this

end Langlands.RealReductive.RealReductiveGroup
