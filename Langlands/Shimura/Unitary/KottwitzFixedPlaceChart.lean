import Langlands.Shimura.Unitary.KottwitzFixedPlaceNorm
import Langlands.Shimura.Unitary.IntegralHermitianCongruence
import Langlands.Shimura.Unitary.HermitianAdjointChart
import Langlands.Shimura.Unitary.HermitianCongruence

/-! # Integral standard matrix charts at conjugation-fixed places -/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Module Matrix
open scoped NumberField TensorProduct Valued WithZero
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzUnramified

open Langlands.Global.AdelicFunctoriality FiniteUnitary

section MatrixOrder

variable {L Γ : Type*} [Field L] [LinearOrderedCommGroupWithZero Γ]
  {n : ℕ} [Nonempty (Fin n)] (v : Valuation L Γ)

local notation "M" => Matrix (Fin n) (Fin n) L

/-- The order-normalizer calculation with a prescribed choice of scalar of each valuation. -/
private theorem exists_normalizedGram (c : L ≃+* L)
    (hval : ∀ t : Γ, ∃ a : L, c a = a ∧ v a = t) (H : Mˣ)
    (hint : ∀ i j r s, v (((↑H⁻¹ : M) * Matrix.single i j 1 * (H : M) : M) r s) ≤ 1) :
    ∃ a : Lˣ, c (a : L) = a ∧ ∃ G : Mˣ,
      H = Units.map (algebraMap L M).toMonoidHom a * G ∧
      (G : M) ∈ v.valuationSubring.toSubring.matrix ∧
      (↑G⁻¹ : M) ∈ v.valuationSubring.toSubring.matrix := by
  classical
  obtain ⟨⟨i, j⟩, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n × Fin n))
    (fun p => v ((H : M) p.1 p.2)) Finset.univ_nonempty
  have hnonzero : v ((H : M) i j) ≠ 0 := by
    intro hz
    apply H.ne_zero
    ext r s
    have h := hmax (r, s) (Finset.mem_univ _)
    change v ((H : M) r s) ≤ v ((H : M) i j) at h
    rw [hz, le_zero_iff, Valuation.zero_iff] at h
    exact h
  obtain ⟨a, hfix, ha⟩ := hval (v ((H : M) i j))
  have ha₀ : a ≠ 0 := by
    intro h
    exact hnonzero (by rw [← ha, h, map_zero])
  let u := Units.mk0 a ha₀
  let B := Units.map (algebraMap L M).toMonoidHom u
  let G := B⁻¹ * H
  have hG : (G : M) = a⁻¹ • (H : M) := by
    rw [Algebra.smul_def]
    rfl
  have hGi : (↑G⁻¹ : M) = a • (↑H⁻¹ : M) := by
    change (↑((B⁻¹ * H)⁻¹) : M) = _
    rw [_root_.mul_inv_rev, inv_inv, Units.val_mul, Algebra.smul_def]
    exact (Algebra.commutes a (↑H⁻¹ : M)).symm
  refine ⟨u, hfix, G, ?_, ?_, ?_⟩
  · change H = B * (B⁻¹ * H)
    rw [← mul_assoc, mul_inv_cancel, one_mul]
  · intro r s
    rw [hG]
    change v (a⁻¹ * (H : M) r s) ≤ 1
    rw [map_mul, map_inv₀, inv_mul_le_one₀ (pos_iff_ne_zero.mpr
      (fun hv => ha₀ ((Valuation.zero_iff v).mp hv))), ha]
    exact hmax (r, s) (Finset.mem_univ _)
  · intro r s
    have hentry : ((↑H⁻¹ : M) * Matrix.single s i 1 * (H : M) : M) r j =
        (↑H⁻¹ : M) r s * (H : M) i j := by
      rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single s]
      · rw [Matrix.single_mul_apply_same, one_mul]
      · intro t _ ht
        rw [Matrix.single_mul_apply_of_ne 1 s i t j ht (H : M), mul_zero]
      · simp
    rw [hGi]
    change v (a * (↑H⁻¹ : M) r s) ≤ 1
    rw [map_mul, ha, mul_comm, ← map_mul, ← hentry]
    exact hint s i r j

end MatrixOrder

section FixedPlace

variable {E K : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K] [Algebra.IsQuadraticExtension E K]
  {p : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}
  (q : FinitePlacesAbove K p) (e : placeConj (E := E) p q = q)

local notation "L" => adicCompletion K (Subtype.val q)
local notation "O" => adicCompletionIntegers K (Subtype.val q)
local notation "c" => completedConjTo q q e
local notation "M" => Matrix (Fin n) (Fin n) L
local notation "S" => (Subring.matrix (ValuationSubring.toSubring O) : Subring M)

omit [NumberField E] in
private def scalarInvolution : AlgebraInvolution ℚ L where
  linear := (c).toRingHom.toRatAlgHom.toLinearMap
  map_one := map_one c
  map_mul a b := (map_mul c a b).trans (mul_comm _ _)
  involutive := fixedPlaceConj_involutive q e

local notation "θ" => matrixTranspose (scalarInvolution q e) n

private theorem exists_fixed_scalar_of_valuation
    (he : q.1.asIdeal.ramificationIdx (𝓞 E) = 1) (t : ℤᵐ⁰) :
    ∃ a : L, c a = a ∧ (Valued.v a : ℤᵐ⁰) = t := by
  let v := q.1.under (𝓞 E)
  have : q.1.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  obtain ⟨a, ha⟩ := v.valuedAdicCompletion_surjective E t
  refine ⟨FiniteExtension.completionMap v q.1 a, ?_, ?_⟩
  · exact completedConjTo_completionMap v q q e (cmConjugation E K).commutes a
  · rw [FiniteExtension.valuation_completionMap, he, pow_one, ha]

omit [NumberField E] in
private theorem maxWittAdjoint_entry (X : M) (i j : Fin n) :
    maxWittAdjoint (scalarInvolution q e) n X i j = c (X j.rev i.rev) := by
  classical
  rw [maxWittAdjoint_formula, Matrix.mul_apply]
  have hleft (k : Fin n) : (maxWittGram L n * θ X) i k = c (X k i.rev) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single i.rev]
    · simp [maxWittGram, matrixTranspose_apply, scalarInvolution]
    · intro l _ hl
      simp [maxWittGram, Ne.symm hl]
    · simp
  simp_rw [hleft]
  rw [Finset.sum_eq_single j.rev]
  · simp [maxWittGram]
  · intro k _ hk
    have hrev : k.rev ≠ j := fun h => hk (by simpa using congrArg Fin.rev h)
    simp [maxWittGram, hrev]
  · simp

omit [NumberField E] in
private theorem integral_gram_congruence (G : Mˣ) (hG : θ (G : M) = G)
    (h₁ : (G : M) ∈ S) (h₂ : (↑G⁻¹ : M) ∈ S) (htwo : IsUnit (2 : O))
    (hnorm : letI := fixedPlaceStar q e
      ∀ a : Oˣ, star (a : O) = a → ∃ u : Oˣ, star (u : O) * (a : O) * u = 1) :
    ∃ P : Mˣ, (P : M) ∈ S ∧ (↑P⁻¹ : M) ∈ S ∧
      θ (P : M) * (G : M) * (P : M) = maxWittGram L n := by
  let := fixedPlaceStar q e
  let ιO : Matrix (Fin n) (Fin n) O →+* M := (O).toSubring.subtype.mapMatrix
  have hinj : Function.Injective ιO := fun _ _ h =>
    Matrix.ext fun i j => Subtype.ext (congrArg (fun X : M => X i j) h)
  let X : Matrix (Fin n) (Fin n) O := fun i j => ⟨(G : M) i j, h₁ i j⟩
  let Y : Matrix (Fin n) (Fin n) O := fun i j => ⟨(↑G⁻¹ : M) i j, h₂ i j⟩
  have hX : ιO X = (G : M) := rfl
  have hY : ιO Y = (↑G⁻¹ : M) := rfl
  have hconj (Z : Matrix (Fin n) (Fin n) O) : ιO Zᴴ = θ (ιO Z) := rfl
  have hgram : ιO (maxWittGram O n) = maxWittGram L n := by
    ext i j
    by_cases h : i.rev = j <;> simp [ιO, maxWittGram, h]
  have hXY : X * Y = 1 := hinj (by rw [map_mul, hX, hY, G.mul_inv, map_one])
  have hYX : Y * X = 1 := hinj (by rw [map_mul, hX, hY, G.inv_mul, map_one])
  have hXstar : Xᴴ = X := hinj (by rw [hconj, hX, hG])
  have hJstar : (maxWittGram O n)ᴴ = maxWittGram O n := by
    apply hinj
    rw [hconj, hgram, maxWittGram_selfAdjoint]
  obtain ⟨_, ⟨U, rfl⟩, hU⟩ := exists_integral_orthonormal_basis htwo hnorm X hXstar
    (⟨⟨X, Y, hXY, hYX⟩, rfl⟩ : IsUnit X)
  obtain ⟨_, ⟨V, rfl⟩, hV⟩ := exists_integral_orthonormal_basis htwo hnorm
    (maxWittGram O n) hJstar (maxWittUnit (C := O) n).isUnit
  let T := U * V⁻¹
  have hT : (T : Matrix (Fin n) (Fin n) O)ᴴ * X * (T : Matrix (Fin n) (Fin n) O) =
      maxWittGram O n := by
    have hcancel : (↑V⁻¹ : Matrix (Fin n) (Fin n) O)ᴴ * (V : Matrix (Fin n) (Fin n) O)ᴴ = 1 := by
      rw [← Matrix.conjTranspose_mul, V.mul_inv, Matrix.conjTranspose_one]
    calc
      _ = (↑V⁻¹ : Matrix (Fin n) (Fin n) O)ᴴ *
          ((U : Matrix (Fin n) (Fin n) O)ᴴ * X * U) * ↑V⁻¹ := by
        simp only [T, Units.val_mul, Matrix.conjTranspose_mul, mul_assoc]
      _ = (↑V⁻¹ : Matrix (Fin n) (Fin n) O)ᴴ *
          ((V : Matrix (Fin n) (Fin n) O)ᴴ * maxWittGram O n * V) * ↑V⁻¹ := by rw [hU, hV]
      _ = _ := by
        rw [← mul_assoc, ← mul_assoc, hcancel, one_mul, mul_assoc, V.mul_inv, mul_one]
  let P := Units.map ιO.toMonoidHom T
  have hP : (P : M) = ιO (T : Matrix (Fin n) (Fin n) O) := rfl
  refine ⟨P, (fun i j => ((T : Matrix (Fin n) (Fin n) O) i j).property),
    (fun i j => ((↑T⁻¹ : Matrix (Fin n) (Fin n) O) i j).property), ?_⟩
  have h := congrArg ιO hT
  rwa [map_mul, map_mul, hconj, ← hP, hX, hgram] at h

variable {A : Type*} [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
  (σ : SecondKindInvolution E K A)

local notation "τ" => tensorConjTo σ q q e

omit [NumberField E] [IsScalarTower E K A] in
private theorem localInvolution_involutive : Function.Involutive τ := by
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s a =>
    rw [tensorConjTo_tmul, tensorConjTo_tmul, fixedPlaceConj_involutive, σ.involution.apply_apply]

variable (split : (q.1.adicCompletion K ⊗[K] A) ≃ₐ[q.1.adicCompletion K]
  Matrix (Fin n) (Fin n) (q.1.adicCompletion K))

omit [NumberField E] [IsScalarTower E K A] in
private theorem matrixLocalInvolution_center (a : L) :
    split (τ (split.symm (algebraMap L M a))) = algebraMap L M (c a) := by
  rw [split.symm.commutes]
  change split (τ (a ⊗ₜ[K] (1 : A))) = _
  rw [tensorConjTo_tmul, σ.involution.apply_one]
  exact split.commutes _

omit [NumberField E] [IsScalarTower E K A] in
private def matrixLocalInvolution : AlgebraInvolution ℚ M where
  linear :=
    { toFun := fun X => split (τ (split.symm X))
      map_add' X Y := by simp only [map_add]
      map_smul' a X := by
        change split (τ (split.symm (a • X))) = a • split (τ (split.symm X))
        simp only [Algebra.smul_def, IsScalarTower.algebraMap_apply ℚ L M, map_mul,
          tensorConjTo_mul]
        have h : c (algebraMap ℚ L a) = algebraMap ℚ L a :=
          (c).toRingHom.map_rat_algebraMap a
        rw [matrixLocalInvolution_center q e σ split, h]
        exact (Algebra.commutes _ _).symm }
  map_one := by simp only [LinearMap.coe_mk, AddHom.coe_mk, map_one, tensorConjTo_one]
  map_mul X Y := by simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, tensorConjTo_mul]
  involutive X := by
    change split (τ (split.symm (split (τ (split.symm X))))) = X
    rw [split.symm_apply_apply, localInvolution_involutive, split.apply_symm_apply]

omit [IsScalarTower E K A] in
set_option maxHeartbeats 600000 in
/-- At a conjugation-fixed place, an integral split chart can be put in standard
antidiagonal form by a change of basis over the valuation ring. -/
theorem exists_fixedPlace_integralChart {ι : Type*} [Fintype ι] (b : Basis ι K A)
    (hn : 0 < n) (he : q.1.asIdeal.ramificationIdx (𝓞 E) = 1)
    (htwo : algebraMap K L ((2 : K)⁻¹) ∈ O)
    (hb : ∀ i j, algebraMap K L (b.repr (σ.involution (b i)) j) ∈ O)
    (hsplit : ∀ x, split x ∈ S ↔ HasIntegralCoordinates b q.1 x) :
    ∃ ψ : (L ⊗[K] A) ≃ₐ[L] M, (∀ x, ψ x ∈ S ↔ HasIntegralCoordinates b q.1 x) ∧
      ∀ x i k, ψ (τ x) i k = c (ψ x k.rev i.rev) := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let ρ := matrixLocalInvolution q e σ split
  obtain ⟨H, hH, hρ⟩ := exists_hermitianGram_of_matrixInvolution (scalarInvolution q e)
    hn (exists_fixedPlaceConj_ne q e) ρ (matrixLocalInvolution_center q e σ split)
  have hint (i k r s : Fin n) :
      (Valued.v (((↑H⁻¹ : M) * Matrix.single i k 1 * (H : M) : M) r s) : ℤᵐ⁰) ≤ 1 := by
    let X : M := Matrix.single k i 1
    have hX : X ∈ S := (Matrix.single_mem_matrix (O).zero_mem).mpr (O).one_mem
    have hX' : θ X = Matrix.single i k 1 := by
      apply Matrix.ext
      intro a b
      by_cases ha : i = a <;> by_cases hb : k = b <;>
        simp [X, matrixTranspose_apply, ha, hb]
    have hX'' : ρ X ∈ S := (hsplit _).mpr ((tensorConjTo_integral_iff σ b q q e hb hb _).mpr
      ((hsplit (split.symm X)).mp (by rwa [split.apply_symm_apply])))
    rw [hρ X, AlgebraInvolution.adjoint_apply, hX'] at hX''
    exact hX'' r s
  obtain ⟨a, ha, G, hHG, hGint, hGiint⟩ := exists_normalizedGram Valued.v c
    (exists_fixed_scalar_of_valuation q e he) H hint
  have hG : θ (G : M) = G := by
    have hform : (G : M) = (a : L)⁻¹ • (H : M) := by
      rw [Algebra.smul_def, hHG, Units.val_mul]
      change (G : M) = algebraMap L M (a : L)⁻¹ * (algebraMap L M (a : L) * (G : M))
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ a.ne_zero, map_one, one_mul]
    rw [hform]
    apply Matrix.ext
    intro i k
    change c ((a : L)⁻¹ * (H : M) k i) = (a : L)⁻¹ * (H : M) i k
    rw [map_mul, map_inv₀, ha]
    have hh := congrArg (fun x : M => x i k) hH
    change c ((H : M) k i) = (H : M) i k at hh
    rw [hh]
  let v := q.1.under (𝓞 E)
  have : q.1.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  obtain ⟨P, hP, hPi, hcongr⟩ := integral_gram_congruence q e G hG hGint hGiint
    (isUnit_two_of_integral_inv q htwo) (fixedPlace_unit_normalization q e v he)
  refine ⟨split.trans (matrixBasisChange (R := L) P), fun x => ?_, fun x i k => ?_⟩
  · change (↑P⁻¹ : M) * split x * (P : M) ∈ S ↔ HasIntegralCoordinates b q.1 x
    rw [← hsplit]
    constructor
    · intro h
      have hh := (S).mul_mem ((S).mul_mem hP h) hPi
      have hc : (P : M) * ((↑P⁻¹ : M) * split x * (P : M) : M) * (↑P⁻¹ : M) = split x := by
        calc
          _ = ((P : M) * (↑P⁻¹ : M)) * split x * ((P : M) * (↑P⁻¹ : M)) := by
            simp only [mul_assoc]
          _ = _ := by rw [P.mul_inv, one_mul, mul_one]
      rwa [hc] at hh
    · exact fun h => (S).mul_mem ((S).mul_mem hPi h) hP
  · change matrixBasisChange (R := L) P (split (τ x)) i k = _
    have hr : split (τ x) = ρ (split x) := by
      change split (τ x) = split (τ (split.symm (split x)))
      rw [split.symm_apply_apply]
    have hchange := matrixBasisChange_adjoint θ G (maxWittUnit n) P hG
      (maxWittGram_selfAdjoint (scalarInvolution q e) n) hcongr (split x)
    change matrixBasisChange (R := ℚ) P (split (τ x)) i k =
      c (matrixBasisChange (R := ℚ) P (split x) k.rev i.rev)
    rw [hr, hρ, adjoint_apply_of_scalar_gram θ H G hH hG a hHG, hchange]
    exact maxWittAdjoint_entry q e _ i k

end FixedPlace

end Langlands.Shimura.KottwitzUnramified
