import Langlands.Shimura.PEL.HarrisNonEllipticDeformation
import Langlands.Shimura.Unitary.SignatureEllipticEigenbasis
import Langlands.Shimura.Unitary.SignatureSimilitudeFrame
import Mathlib.LinearAlgebra.Matrix.Permutation

/-! # Ordinary diagonalization of elliptic semisimple Harris points -/

noncomputable section

open Algebra Matrix NumberField
open scoped Classical

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

section Signature

variable {n r : ℕ}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "J" => signatureMatrix n r
local notation "sgn" b:max => (fun i : Fin n => if b i then (1 : ℂ) else -1)

private theorem negativeColumns_unique (hr : n ≤ r + 1) (U : Matˣ) (b : Fin n → Bool)
    (hGram : U.valᴴ * J * U.val = diagonal (sgn b))
    {i j : Fin n} (hi : b i = false) (hj : b j = false) : i = j := by
  by_contra hij
  refine false_of_nonpositive_orthogonal_pair hr
    (v := U.val *ᵥ Pi.single i 1) (w := U.val *ᵥ Pi.single j 1) ?_ ?_ ?_ ?_
  · intro a c h
    have hzero : a • Pi.single i (1 : ℂ) + c • Pi.single j 1 = 0 := by
      apply eq_zero_of_unit_mulVec_eq_zero U
      rwa [mulVec_add, mulVec_smul, mulVec_smul]
    exact ⟨by simpa [hij] using congrFun hzero i, by simpa [Ne.symm hij] using congrFun hzero j⟩
  · rw [← dotProduct_gram_mulVec, single_dotProduct_mulVec_single, hGram, diagonal_apply_eq, hi]
    norm_num
  · rw [← dotProduct_gram_mulVec, single_dotProduct_mulVec_single, hGram, diagonal_apply_eq, hj]
    norm_num
  · rw [← dotProduct_gram_mulVec, single_dotProduct_mulVec_single, hGram, diagonal_apply_ne _ hij]

private theorem exists_permutation_of_signGram (hr : r ≤ n) (hr' : n ≤ r + 1)
    (U : Matˣ) (b : Fin n → Bool) (hGram : U.valᴴ * J * U.val = diagonal (sgn b)) :
    ∃ p : Equiv.Perm (Fin n), ∀ i, (sgn b) (p i) = if i.val < r then 1 else -1 := by
  by_cases h : r = n
  · subst r
    refine ⟨Equiv.refl _, fun i => ?_⟩
    have hb : b i = true := by
      by_contra hb
      have hbi : b i = false := by cases hbi : b i <;> simp_all
      have hne : U.val *ᵥ Pi.single i (1 : ℂ) ≠ 0 := by
        intro hz
        have he := congrFun (eq_zero_of_unit_mulVec_eq_zero U hz) i
        simp at he
      have hpos := re_signatureForm_pos (r := n) hne
        (fun j hj => (not_le_of_gt j.isLt hj).elim)
      rw [← dotProduct_gram_mulVec, single_dotProduct_mulVec_single, hGram, diagonal_apply_eq,
        hbi] at hpos
      norm_num at hpos
    simp [hb, i.isLt]
  · let l : Fin n := ⟨r, by omega⟩
    have hneg : ∃ j, b j = false := by
      by_contra hn
      have hpos (j : Fin n) : b j = true := by
        cases hj : b j
        · exact (hn ⟨j, hj⟩).elim
        · rfl
      have hGramOne : U.valᴴ * J * U.val = 1 := by
        rw [hGram]
        simp [hpos]
      let x : Fin n → ℂ := U⁻¹.val *ᵥ Pi.single l 1
      have hx : U.val *ᵥ x = Pi.single l 1 := by
        simp only [x, mulVec_mulVec, U.mul_inv, one_mulVec]
      have he : star x ⬝ᵥ ((1 : Mat) *ᵥ x) = J l l := by
        rw [← hGramOne, dotProduct_gram_mulVec, hx, single_dotProduct_mulVec_single]
      rw [one_mulVec] at he
      have hre := congrArg Complex.re he
      simp only [signatureMatrix, diagonal_apply_eq, l, lt_self_iff_false, ite_false,
        Complex.neg_re, Complex.one_re] at hre
      rw [re_star_dotProduct_self] at hre
      have hnn := Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) => Complex.normSq_nonneg (x i))
      linarith
    obtain ⟨j, hj⟩ := hneg
    let p : Equiv.Perm (Fin n) := Equiv.swap l j
    have hp : p l = j := Equiv.swap_apply_left l j
    refine ⟨p, fun i => ?_⟩
    by_cases hi : i = l
    · subst i
      simp [hp, hj, l]
    · have hlt : i.val < r := by
        by_contra h'
        exact hi (Fin.ext (by dsimp [l]; omega))
      have hbi : b (p i) = true := by
        by_contra hb
        have hfalse : b (p i) = false := by cases hbi : b (p i) <;> simp_all
        have he := negativeColumns_unique hr' U b hGram hfalse hj
        exact hi (p.injective (he.trans hp.symm))
      simp [hbi, hlt]

private theorem diagonal_mul_perm (p : Equiv.Perm (Fin n)) (a : Fin n → ℂ) :
    diagonal a * (p⁻¹).permMatrix ℂ = (p⁻¹).permMatrix ℂ * diagonal (a ∘ p) := by
  ext i j
  rw [diagonal_mul, mul_diagonal]
  simp only [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq]
  split
  · rename_i hij
    rw [mul_one, one_mul, Function.comp_apply, ← hij, Equiv.Perm.inv_def, Equiv.apply_symm_apply]
  · rw [mul_zero, zero_mul]

private theorem exists_signatureUnitary_eigenbasis (hr : r ≤ n) (hr' : n ≤ r + 1)
    (g : Mat) (c : ℝ) (hc : c ≠ 0)
    (hg : g * signatureAdjoint n r g = algebraMap ℝ Mat c)
    (hss : Module.End.IsSemisimple g.toLin')
    (hell : ∀ z ∈ g.charpoly.roots, Complex.normSq z = c) :
    ∃ (V : signatureUnitary n r) (d : Fin n → ℂ), g * V.val.val = V.val.val * diagonal d := by
  obtain ⟨U, d, b, hU, _, hGram⟩ := exists_signature_orthonormal_eigenbasis r g c hc hg hss hell
  obtain ⟨p, hp⟩ := exists_permutation_of_signGram hr hr' U b hGram
  let W : Matˣ := (permMatrixHom (n := Fin n) (R := ℂ)).toHomUnits p
  have hW : W.valᴴ = W⁻¹.val := by
    change ((p⁻¹).permMatrix ℂ)ᴴ = (permMatrixHom (R := ℂ) p⁻¹)
    rw [conjTranspose_permMatrix, permMatrixHom_apply]
  have hJW : diagonal (sgn b) * W.val = W.val * J := by
    have h : (sgn b ∘ p) = fun i => if i.val < r then (1 : ℂ) else -1 := funext hp
    change diagonal (sgn b) * (p⁻¹).permMatrix ℂ = (p⁻¹).permMatrix ℂ * diagonal _
    rw [diagonal_mul_perm, h]
  let V := U * W
  have hV : V.valᴴ * J * V.val = J := by
    calc
      _ = W.valᴴ * ((U.valᴴ * J * U.val) * W.val) := by
        simp only [V, Units.val_mul, conjTranspose_mul, mul_assoc]
      _ = W.valᴴ * (W.val * J) := by rw [hGram, hJW]
      _ = _ := by rw [← mul_assoc, hW, W.inv_mul, one_mul]
  refine ⟨⟨V, mem_signatureUnitary_of_conjTranspose_mul V hV⟩, d ∘ p, ?_⟩
  change g * (U.val * W.val) = (U.val * W.val) * diagonal (d ∘ p)
  have hDW : diagonal d * W.val = W.val * diagonal (d ∘ p) := diagonal_mul_perm p d
  rw [← mul_assoc, hU, mul_assoc, hDW, ← mul_assoc]

end Signature

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "P" => pointMatrices D C

/-- Every elliptic semisimple real Harris point can be conjugated to a diagonal
point in the signature charts by a real element of multiplier one. -/
def HarrisMultiplierOneEllipticDiagonalizationStatement : Prop :=
  ∀ γ : G, IsSemisimple D C γ → IsElliptic D C γ →
    ∃ q : G, multiplier σ q = 1 ∧
      ∃ d : (E →+* ℝ) → Fin n → ℂ, ∀ τ, P (q⁻¹ * γ * q) τ = diagonal (d τ)

theorem harrisMultiplierOneEllipticDiagonalization : HarrisMultiplierOneEllipticDiagonalizationStatement D C := by
  intro γ hss hell
  have h (τ : E →+* ℝ) : ∃ (k : signatureUnitary n (if τ = C.distinguished then n - 1 else n))
      (d : Fin n → ℂ), P γ τ * k.val.val = k.val.val * diagonal d := by
    let r := if τ = C.distinguished then n - 1 else n
    have hr : r ≤ n := by dsimp [r]; split <;> omega
    have hr' : n ≤ r + 1 := by dsimp [r]; split <;> omega
    exact exists_signatureUnitary_eigenbasis hr hr' _ _ (multiplier σ γ).ne_zero
      (congrFun (pointMatrices_similitude D C γ) τ) (hss τ) (hell τ)
  choose k d hk using h
  let q := unitaryPointHom D C k
  refine ⟨q, multiplier_unitaryPointHom D C k, d, fun τ => ?_⟩
  have hk' : P γ τ * P q τ = P q τ * diagonal (d τ) := by
    rw [pointMatrices_unitaryPointHom]
    exact hk τ
  rw [pointMatrices_mul_apply, pointMatrices_mul_apply, mul_assoc, hk', ← mul_assoc,
    pointMatrices_inv_mul, Matrix.one_mul]

end Langlands.Shimura.KottwitzReal
