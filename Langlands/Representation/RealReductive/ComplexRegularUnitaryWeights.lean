import Langlands.Representation.RealReductive.ComplexGroupCentralCharacter
import Langlands.Representation.RealReductive.DiracGLBound
import Langlands.Representation.RealReductive.DiracWeightInequalityStatement
import Langlands.Representation.Archimedean.ComplexLanglandsLowestKTypeStatement
import Langlands.Representation.Archimedean.ComplexGelfandSeparation
import Langlands.Representation.Archimedean.LowestKTypeVector

/-!
# Weights and compact actions for the regular unitary representations of `GL_n(ℂ)`

Auxiliary results for the identification of a unitary irreducible representation of
`GL_n(ℂ)` with the infinitesimal character of `(-w₀κ, κ)`:

* `complexCompactAction_gkLie`: the complexified compact action of `Z` on the
  `U(n)`-finite vectors of `P` is `P.lie (Z, -Zᵀ)`;
* `lie_compactPair_mem_orbitSpan`: the span of a `U(n)`-orbit of a `U(n)`-finite vector is
  stable under these operators;
* `regularWeight κ = -w₀κ + ρ` and its gaps (`two_mul_sub_le_regularWeight`);
* `casimir_sum`: the Casimir scalars of the two factors give `‖2 (−w₀κ + ρ)‖²`.
-/

noncomputable section

open Langlands.Archimedean Langlands.Shimura Langlands.Shimura.ClozelRealPlace
open Langlands.LocalFactor.Archimedean Langlands.RealReductive.Dirac
open scoped TensorProduct Matrix ComplexConjugate

set_option autoImplicit false

namespace Langlands.RealReductive.ComplexGroupGK

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

/-! ## The complexified compact action -/

theorem complexification_add_I_smul (Z : Matrix (Fin n) (Fin n) ℂ) :
    complexification (fun _ : Unit => (2 : ℂ)⁻¹ • (Z - Zᴴ)) +
      Complex.I • complexification (fun _ : Unit => (2 * Complex.I)⁻¹ • (Z + Zᴴ)) =
      compactPair Z := by
  apply HarrisUnitaryLieAlgebra.ext
  funext b
  ext i j
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  cases b
  · change (2 : ℂ)⁻¹ * (Z i j - star (Z j i)) + Complex.I * ((2 * Complex.I)⁻¹ *
      (Z i j + star (Z j i))) = Z i j
    field_simp
    ring
  · change conj ((2 : ℂ)⁻¹ * (Z i j - star (Z j i))) + Complex.I * conj ((2 * Complex.I)⁻¹ *
      (Z i j + star (Z j i))) = -Z j i
    simp only [map_mul, map_sub, map_add, map_inv₀, Complex.conj_I, RCLike.star_def,
      Complex.conj_conj, map_ofNat]
    field_simp
    ring

/-- The complexified compact action on the `U(n)`-finite vectors of `P` is `Z ↦ P.lie (Z, -Zᵀ)`. -/
theorem complexCompactAction_gkLie (P : ComplexGroupRepresentation n)
    (Z : Matrix (Fin n) (Fin n) ℂ) :
    complexCompactAction (gkLie P) Z = P.lie (compactPair Z) := by
  have hI : Complex.I ⊗ₜ[ℝ] ((2 * Complex.I)⁻¹ • (Z + Zᴴ)) =
      Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] ((2 * Complex.I)⁻¹ • (Z + Zᴴ))) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [complexCompactAction, hI, map_add, map_smul, gkLie_tmul, gkLie_tmul, one_smul, one_smul,
    ← map_smul, ← map_add, complexification_add_I_smul]

/-- The span of a `U(n)`-orbit is stable under `P.lie (Z, -Zᵀ)`. -/
theorem lie_compactPair_mem_orbitSpan (P : ComplexGroupRepresentation n)
    (v : (complexFinite n P.action).toSubmodule) (Z : Matrix (Fin n) (Fin n) ℂ)
    (w : (complexFinite n P.action).toSubmodule)
    (hw : w ∈ FiniteVectors.orbitSpan (kRep P) v) :
    P.lie (compactPair Z) w ∈ FiniteVectors.orbitSpan (kRep P) v := by
  have : FiniteDimensional ℂ (FiniteVectors.orbitSpan (kRep P) v) := isFiniteVector_kRep P v
  have hskew : ∀ Y : Matrix (Fin n) (Fin n) ℂ, star Y = -Y →
      gkLie P ((1 : ℂ) ⊗ₜ[ℝ] Y) w ∈ FiniteVectors.orbitSpan (kRep P) v := by
    intro Y hY
    refine mem_of_hasDerivAt (FiniteVectors.orbitSpan (kRep P) v) (f := fun t => kRep P (skewExp (t • Y)
      (star_real_smul_of_skew hY t)) w)
      (fun t => (FiniteVectors.orbitSubrepresentation (kRep P) v).apply_mem_toSubmodule _ hw) ?_
    rw [gkLie_tmul, one_smul]
    exact hasDerivAt_kRep P _ Y (skewExp_zero_smul hY) (hasDerivAt_skewExp_entry hY) w
  rw [← complexCompactAction_gkLie, complexCompactAction]
  have hI : Complex.I ⊗ₜ[ℝ] ((2 * Complex.I)⁻¹ • (Z + Zᴴ)) =
      Complex.I • ((1 : ℂ) ⊗ₜ[ℝ] ((2 * Complex.I)⁻¹ • (Z + Zᴴ))) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [hI, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
  refine Submodule.add_mem _ (hskew _ ?_) (Submodule.smul_mem _ _ (hskew _ ?_))
  · exact LowestKType.star_skewPart Z
  · exact LowestKType.star_imPart Z

/-! ## The regular weight -/

/-- The weight `λ = -w₀κ + ρ`: `λ_i = -κ(n - 1 - i) + (n - 1)/2 - i`. -/
def regularWeight (κ : Fin n → ℤ) (i : Fin n) : ℝ := -(κ i.rev : ℝ) + glRho n i

theorem sub_le_of_strictAnti {κ : Fin n → ℤ} (hκ : StrictAnti κ) {a b : Fin n} (hab : a < b) :
    ((b : ℕ) : ℤ) - (a : ℕ) ≤ κ a - κ b := by
  cases n with
  | zero => exact a.elim0
  | succ m =>
    have hanti : Antitone fun p : Fin (m + 1) => κ p + ((p : ℕ) : ℤ) := by
      rw [Fin.antitone_iff_succ_le]
      intro i
      have h : κ i.succ < κ (Fin.castSucc i) := hκ Fin.castSucc_lt_succ
      simp only [Fin.val_succ, Fin.val_castSucc]
      push_cast
      omega
    have := hanti hab.le
    simp only at this
    omega

/-- **The gaps of `λ`.** `λ_i - λ_j ≥ 2 (j - i)` for `i < j`. -/
theorem two_mul_sub_le_regularWeight {κ : Fin n → ℤ} (hκ : StrictAnti κ) (i j : Fin n)
    (hij : i < j) : 2 * ((j : ℝ) - (i : ℝ)) ≤ regularWeight κ i - regularWeight κ j := by
  have hrev : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
  have h := sub_le_of_strictAnti hκ hrev
  have hcast : (((i.rev : ℕ) : ℤ) : ℝ) - ((j.rev : ℕ) : ℤ) ≤ (κ j.rev : ℝ) - κ i.rev := by
    exact_mod_cast h
  have hi : ((i.rev : ℕ) : ℝ) = (n : ℝ) - 1 - (i : ℝ) := by
    rw [Fin.val_rev]
    have := i.isLt
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have hj : ((j.rev : ℕ) : ℝ) = (n : ℝ) - 1 - (j : ℝ) := by
    rw [Fin.val_rev]
    have := j.isLt
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  push_cast at hcast
  rw [hi, hj] at hcast
  simp only [regularWeight, glRho]
  linarith

theorem regularWeight_rev (κ : Fin n → ℤ) (p : Fin n) :
    regularWeight κ p.rev = -((κ p : ℝ) + glRho n p) := by
  rw [regularWeight, Fin.rev_rev, DiracGL.glRho_rev]
  ring

/-! ## The Casimir scalars -/

theorem sum_lt_sub_real (μ : Fin n → ℝ) :
    ∑ p, ∑ q, (if p < q then μ p - μ q else 0) = 2 * ∑ p, μ p * glRho n p := by
  apply Complex.ofReal_injective
  have h := DiracGL.sum_lt_sub (fun p => (μ p : ℂ))
  push_cast
  simp only [apply_ite Complex.ofReal, Complex.ofReal_sub, Complex.ofReal_zero]
  rw [h]
  simp [glRho]

theorem casimirValue_eq (μ : Fin n → ℤ) :
    casimirValue μ = ∑ p, ((μ p : ℝ) + glRho n p) ^ 2 - ∑ p, glRho n p ^ 2 := by
  rw [casimirValue, sum_lt_sub_real]
  simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
  ring_nf

/-- **The Casimir scalars.** `2 (c₀ + c₁) + 4 ‖ρ‖² = ‖2λ‖²` for the weight `(-w₀κ, κ)`. -/
theorem casimir_sum (κ : Fin n → ℤ) :
    2 * (casimirValue (baseChangeWeight κ false) + casimirValue (baseChangeWeight κ true)) +
      4 * ∑ p, glRho n p ^ 2 = ∑ p, (2 * regularWeight κ p) ^ 2 := by
  rw [casimirValue_eq, casimirValue_eq]
  have h1 : ∑ p, (((baseChangeWeight κ false p : ℤ) : ℝ) + glRho n p) ^ 2 =
      ∑ p, regularWeight κ p ^ 2 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [baseChangeWeight, regularWeight]
  have h2 : ∑ p, (((baseChangeWeight κ true p : ℤ) : ℝ) + glRho n p) ^ 2 =
      ∑ p, regularWeight κ p ^ 2 := by
    rw [← Equiv.sum_comp Fin.revPerm (fun p => regularWeight κ p ^ 2)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Fin.revPerm_apply, regularWeight_rev]
    simp only [baseChangeWeight, ite_true]
    ring
  rw [h1, h2]
  simp only [mul_pow, ← Finset.mul_sum]
  ring

end Langlands.RealReductive.ComplexGroupGK
