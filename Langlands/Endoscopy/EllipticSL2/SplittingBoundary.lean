import Langlands.Endoscopy.EllipticSL2.GeometricCoordinates
import Langlands.Endoscopy.LocalDuality.QuadraticCocycle
import Langlands.Endoscopy.LocalDuality.QuadraticPairing

/-! # The quadratic boundary of the elliptic SL₂ splitting matrix -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.EllipticSL2

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality TwistedConjugacy
open Matrix.SpecialLinearGroup LocalClassField
open scoped _root_.CategoryTheory.MonObj MatrixGroups QuadraticAlgebra Classical

variable {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
  {d : F} [Fact (¬ IsSquare d)]

local notation "A" => CommRingCat.of F
local notation "R" => CommAlgCat.of F K
local notation "T" => WeilGm.normOne A (Extension d)
local notation "deg" => Algebra.IsQuadraticExtension.finrank_eq_two F (Extension d)

/-- The rational norm parameter for root value `2ω` in the splitting computation,
with the pinned upper root vector scaled by `t`. -/
def splittingUnit (d : F) [Fact (¬ IsSquare d)] (t : Fˣ) : Fˣ :=
  Units.mk0 (4 * d * (t : F)) (mul_ne_zero (mul_ne_zero (by norm_num)
    (by intro h; exact (Fact.out : ¬ IsSquare d) (h.symm ▸ IsSquare.zero))) t.ne_zero)

variable (τ : Extension d →ₐ[F] K) (t : Fˣ)

section Matrix

variable [CharZero K]

local notation "u" => τ ω
local notation "hu" => eval_omega_ne_zero τ
local notation "g" => eigenbasis (u) (hu)

omit [CharZero F] [CharZero K] [Fact (¬ IsSquare d)] in
theorem fixes_embedding_iff (σ : K ≃ₐ[F] K) :
    σ.symm.toAlgHom.comp τ = τ ↔ σ (u) = u := by
  constructor
  · intro h
    exact (σ.symm_apply_eq.mp (DFunLike.congr_fun h ω)).symm
  · intro h
    apply AlgHom.ext
    intro x
    change σ.symm (τ x) = τ x
    apply σ.symm_apply_eq.mpr
    rw [eval_extension τ x, map_add, map_mul, σ.commutes, σ.commutes, h]

/-- The ambient expression `g x(σ) n(σ) σ(g)⁻¹` for the standard quadratic
`a`-data and the ordered eigenbasis `g`. -/
def splittingMatrix (σ : K ≃ₐ[F] K) : SL(2, K) :=
  let ht := (map_ne_zero_iff _ (algebraMap F K).injective).mpr t.ne_zero
  let m := if σ (u) = u then 1 else
    diag2 (2 * u) (mul_ne_zero (by norm_num) (hu)) * tits (algebraMap F K t) ht
  (g) * m * (Matrix.SpecialLinearGroup.map σ.toRingEquiv.toRingHom (g))⁻¹

omit [CharZero F] in
private theorem map_eigenbasis (σ : K ≃ₐ[F] K) :
    Matrix.SpecialLinearGroup.map σ.toRingEquiv.toRingHom (g) =
      eigenbasis (σ (u)) ((map_ne_zero_iff _ σ.injective).mpr (hu)) := by
  apply Subtype.ext
  change (g).val.map σ = _
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eigenbasis, map_ofNat]

theorem splittingMatrix_diagonal (σ : K ≃ₐ[F] K) :
    let v : Kˣ := if σ.symm.toAlgHom.comp τ = τ then 1 else
      Units.map (algebraMap F K).toMonoidHom (splittingUnit d t)
    (g)⁻¹ * splittingMatrix τ t σ * (g) = diag2 (v : K) v.ne_zero := by
  intro v
  unfold splittingMatrix
  dsimp only
  by_cases he : σ (u) = u
  · have hv : v = 1 := ite_eq_left ((fixes_embedding_iff τ σ).mpr he)
    have hg : Matrix.SpecialLinearGroup.map σ.toRingEquiv.toRingHom (g) = g := by
      rw [map_eigenbasis]
      congr 1
    rw [ite_eq_left he, hg, mul_one, mul_inv_cancel, mul_one, inv_mul_cancel]
    apply Subtype.ext
    rw [diag2_coe', hv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · have hn : σ (u) = -(u) := by
      have hs : σ (u) ^ 2 = (u) ^ 2 := by
        rw [← map_pow, eval_omega_sq, σ.commutes]
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left he
    have hg : Matrix.SpecialLinearGroup.map σ.toRingEquiv.toRingHom (g) =
        eigenbasis (-(u)) (neg_ne_zero.mpr (hu)) := by
      rw [map_eigenbasis]
      congr 1
    have hv : (v : K) = 4 * (u) ^ 2 * algebraMap F K t := by
      have h' : σ.symm.toAlgHom.comp τ ≠ τ := mt (fixes_embedding_iff τ σ).mp he
      unfold v
      rw [ite_eq_right h']
      change algebraMap F K (4 * d * (t : F)) = _
      rw [map_mul, map_mul, map_ofNat, eval_omega_sq]
    rw [ite_eq_right he, hg, ← mul_assoc, inv_mul_cancel_left, mul_assoc]
    have ht := (map_ne_zero_iff _ (algebraMap F K).injective).mpr t.ne_zero
    refine Eq.trans ?_ ((splittingTerm_standard (u) (algebraMap F K t) (hu) ht).trans ?_)
    · unfold splittingTerm
      rw [mul_inv_rev, inv_inv]
    · congr 1
      exact hv.symm

end Matrix

variable [IsSepClosure F K]

/-- The norm-one cocycle with norm parameter `4dt`. -/
abbrev splittingBoundaryCocycle : Cocycle (K ≃ₐ[F] K) (affinePoints (T) R) :=
  quadraticBoundaryCocycle F (Extension d) K (deg) τ (splittingUnit d t)

theorem splittingBoundaryCocycle_matrix [CharZero K] (σ : K ≃ₐ[F] K) :
    SpecialLinear.affinePointsEquiv (Fin 2) A R
      ((splittingBoundaryCocycle τ t).val σ ≫ (schemeEmbed d).hom.hom) =
        splittingMatrix τ t σ := by
  let h := eigenbasis (τ ω) (eval_omega_ne_zero τ)
  apply mul_left_cancel (a := h⁻¹)
  refine mul_right_cancel (show _ * h = _ * h from ?_)
  rw [eigenbasis_diagonalizes_geometric τ, splittingMatrix_diagonal]
  congr 1
  exact congrArg Units.val
    (quadraticBoundaryCocycle_coordinate F (Extension d) K (deg) τ (splittingUnit d t) σ)

/-- The class of the explicit splitting matrix on the multiplication torus. -/
def splittingBoundaryClass : NormOneH1 F (Extension d) K :=
  quadraticBoundaryClass F (Extension d) K (deg) τ (splittingUnit d t)

theorem splittingBoundaryClass_spec :
    IsNormBoundary F (Extension d) K (splittingUnit d t) (splittingBoundaryClass τ t) :=
  quadraticBoundaryClass_spec F (Extension d) K (deg) τ (splittingUnit d t)

local instance torusComm : IsCommMonObj (T).X := (schemeTorus d).comm

theorem splittingBoundaryClass_character (hl : LocalClasses d)
    (χ : NormOneH1 F (Extension d) K →* ℂˣ) (hχ : IsNormCharacter F (Extension d) K χ) :
    (χ (splittingBoundaryClass τ t) : ℂ) = normWeight d (-1) * normWeight d t := by
  rw [hχ _ _ (splittingBoundaryClass_spec τ t), ← normWeight_unit]
  exact normWeight_splitting hl t

end Langlands.Endoscopy.EllipticSL2
