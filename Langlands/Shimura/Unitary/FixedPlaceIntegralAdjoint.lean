import Langlands.Shimura.Unitary.HermitianAdjointChart
import Langlands.Shimura.Unitary.IntegralAdjointNormalization

/-!
# A unimodular Hermitian matrix for an involution preserving a matrix order
-/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix
open scoped NumberField Valued WithZero Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Shimura.KottwitzUnramified

open Langlands.Global.AdelicFunctoriality FiniteUnitary

variable {E K : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K] [Algebra E K]
  [Algebra.IsQuadraticExtension E K] {p : HeightOneSpectrum (𝓞 ℚ)}
  (q : FinitePlacesAbove K p) (e : placeConj (E := E) p q = q) {n : ℕ}

local notation "L" => adicCompletion K (Subtype.val q)
local notation "O" => adicCompletionIntegers K (Subtype.val q)
local notation "c" => completedConjTo q q e
local notation "M" => Matrix (Fin n) (Fin n) L
local notation "N" => Matrix (Fin n) (Fin n) O
set_option quotPrecheck false in
local notation "ιO" => (O).toSubring.subtype.mapMatrix

omit [NumberField E] in
private def coefficientInvolution : AlgebraInvolution ℚ L where
  linear := (c).toRingHom.toRatAlgHom.toLinearMap
  map_one := map_one c
  map_mul a b := (map_mul c a b).trans (mul_comm _ _)
  involutive := fixedPlaceConj_involutive q e

local notation "θ" => matrixTranspose (coefficientInvolution q e) n

omit [NumberField E] in
/-- A Hermitian Gram matrix over the fixed-place valuation ring with the specified
adjoint after extension to the completed field. -/
structure FixedPlaceIntegralGram (ρ : AlgebraInvolution ℚ M) where
  gram : Nˣ
  hermitian : letI := fixedPlaceStar q e; (gram : N)ᴴ = gram
  adjoint (X : M) : ρ X = ιO (↑gram⁻¹ : N) * θ X * ιO (gram : N)

omit [NumberField E] in
theorem FixedPlaceIntegralGram.adjoint_integral {ρ : AlgebraInvolution ℚ M}
    (G : FixedPlaceIntegralGram q e ρ) (Y : N) :
    letI := fixedPlaceStar q e
    ρ (ιO Y) = ιO ((↑G.gram⁻¹ : N) * Yᴴ * (G.gram : N)) := by
  let := fixedPlaceStar q e
  rw [G.adjoint, map_mul, map_mul]
  rfl

private theorem exists_fixed_scalar
    (he : q.1.asIdeal.ramificationIdx (𝓞 E) = 1) (t : ℤᵐ⁰) :
    ∃ a : L, c a = a ∧ (Valued.v a : ℤᵐ⁰) = t := by
  let v := q.1.under (𝓞 E)
  have : q.1.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  obtain ⟨a, ha⟩ := v.valuedAdicCompletion_surjective E t
  refine ⟨FiniteExtension.completionMap v q.1 a, ?_, ?_⟩
  · exact completedConjTo_completionMap v q q e (cmConjugation E K).commutes a
  · rw [FiniteExtension.valuation_completionMap, he, pow_one, ha]

set_option maxHeartbeats 800000 in
/-- An involution inducing the fixed-place conjugation on scalars and preserving the
standard matrix order is adjoint to an invertible integral Hermitian matrix. -/
theorem nonempty_fixedPlaceIntegralGram (hn : 0 < n)
    (he : q.1.asIdeal.ramificationIdx (𝓞 E) = 1)
    (ρ : AlgebraInvolution ℚ M)
    (hcenter : ∀ a : L, ρ (algebraMap L M a) = algebraMap L M (c a))
    (horder : ∀ X : M, (∀ i j, X i j ∈ O) → ∀ i j, ρ X i j ∈ O) :
    Nonempty (FixedPlaceIntegralGram q e ρ) := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let := fixedPlaceStar q e
  obtain ⟨H, hH, hρ⟩ :=
    exists_hermitianGram_of_matrixInvolution (coefficientInvolution q e) hn
      (exists_fixedPlaceConj_ne q e) ρ hcenter
  have hformula (X : M) : ρ X = (↑H⁻¹ : M) * θ X * (H : M) :=
    (hρ X).trans (AlgebraInvolution.adjoint_apply _ _ _ _)
  have hsingle (i j : Fin n) : θ (Matrix.single j i (1 : L)) = Matrix.single i j 1 := by
    apply Matrix.ext
    intro r s
    change (c) ((Matrix.single j i (1 : L)) s r) = (Matrix.single i j (1 : L)) r s
    simp [Matrix.single_apply, and_comm, apply_ite]
  have hint (i j r s : Fin n) :
      ((↑H⁻¹ : M) * Matrix.single i j (1 : L) * (H : M)) r s ∈ O := by
    rw [← hsingle i j, ← hformula]
    exact horder _ (fun k l => by
      rw [Matrix.single_apply]
      split_ifs with h
      · exact (O).one_mem
      · exact (O).zero_mem) r s
  let v : Valuation L ℤᵐ⁰ := Valued.v
  obtain ⟨⟨i, j⟩, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n × Fin n))
    (fun s => v ((H : M) s.1 s.2)) Finset.univ_nonempty
  have hmax' (r s : Fin n) : v ((H : M) r s) ≤ v ((H : M) i j) :=
    hmax (r, s) (Finset.mem_univ _)
  have hne : v ((H : M) i j) ≠ 0 := by
    intro h
    apply H.ne_zero
    apply Matrix.ext
    intro r s
    have h' := hmax' r s
    rw [h, le_zero_iff, Valuation.zero_iff] at h'
    exact h'
  obtain ⟨a, hafix, ha⟩ := exists_fixed_scalar q e he (v ((H : M) i j))
  have ha₀ : a ≠ 0 := by
    intro h
    exact hne (by rw [← ha, h, map_zero])
  let X : M := a⁻¹ • (H : M)
  let Y : M := a • (↑H⁻¹ : M)
  have hX (r s : Fin n) : X r s ∈ O := by
    have hva : 0 < v a := by rw [ha]; exact pos_iff_ne_zero.mpr hne
    change v (a⁻¹ * (H : M) r s) ≤ 1
    rw [map_mul, map_inv₀, inv_mul_le_one₀ hva, ha]
    exact hmax' r s
  have hY (r s : Fin n) : Y r s ∈ O := by
    have hentry : ((↑H⁻¹ : M) * Matrix.single s i (1 : L) * (H : M)) r j =
        (↑H⁻¹ : M) r s * (H : M) i j := by
      rw [Matrix.mul_assoc, Matrix.mul_apply, Finset.sum_eq_single s]
      · rw [Matrix.single_mul_apply_same, one_mul]
      · intro t _ ht
        rw [Matrix.single_mul_apply_of_ne 1 s i t j ht (H : M), mul_zero]
      · simp
    have h := hint s i r j
    change v (((↑H⁻¹ : M) * Matrix.single s i (1 : L) * (H : M)) r j) ≤ 1 at h
    rw [hentry, map_mul, ← ha] at h
    change v (a * (↑H⁻¹ : M) r s) ≤ 1
    rw [map_mul, mul_comm]
    exact h
  let X₀ : N := fun i j => ⟨X i j, hX i j⟩
  let Y₀ : N := fun i j => ⟨Y i j, hY i j⟩
  let ι : N →+* M := ιO
  have hinj : Function.Injective ι := fun _ _ h =>
    Matrix.ext fun i j => Subtype.ext (congrArg (fun Z : M => Z i j) h)
  have hιX : ι X₀ = X := rfl
  have hιY : ι Y₀ = Y := rfl
  have hXY : X₀ * Y₀ = 1 := by
    apply hinj
    rw [map_mul, hιX, hιY, map_one]
    dsimp only [X, Y]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ha₀, one_smul, H.mul_inv]
  have hYX : Y₀ * X₀ = 1 := by
    apply hinj
    rw [map_mul, hιX, hιY, map_one]
    dsimp only [X, Y]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ha₀, one_smul, H.inv_mul]
  refine ⟨⟨⟨X₀, Y₀, hXY, hYX⟩, ?_, fun Z => ?_⟩⟩
  · apply hinj
    change θ X = X
    have hsmul : θ X = a⁻¹ • θ (H : M) := by
      apply Matrix.ext
      intro r s
      change c (a⁻¹ * (H : M) s r) = a⁻¹ * c ((H : M) s r)
      rw [map_mul, map_inv₀, hafix]
    rw [hsmul, hH]
  · change ρ Z = Y * θ Z * X
    rw [hformula]
    dsimp only [X, Y]
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ ha₀,
      one_smul]

/-- Choose an integral Hermitian matrix for the given fixed-place adjoint. -/
def fixedPlaceIntegralGram (hn : 0 < n)
    (he : q.1.asIdeal.ramificationIdx (𝓞 E) = 1)
    (ρ : AlgebraInvolution ℚ M)
    (hcenter : ∀ a : L, ρ (algebraMap L M a) = algebraMap L M (c a))
    (horder : ∀ X : M, (∀ i j, X i j ∈ O) → ∀ i j, ρ X i j ∈ O) :
    FixedPlaceIntegralGram q e ρ :=
  (nonempty_fixedPlaceIntegralGram q e hn he ρ hcenter horder).some

/-- Normalize a self-adjoint integral unit using the integral Gram matrix of the adjoint. -/
theorem FixedPlaceIntegralGram.exists_normalizingUnit
    (he : q.1.asIdeal.ramificationIdx (𝓞 E) = 1) {ρ : AlgebraInvolution ℚ M}
    (G : FixedPlaceIntegralGram q e ρ) (s : Nˣ)
    (hs : ρ (ιO (s : N)) = ιO (s : N)) :
    ∃ g : Nˣ, ιO (g : N) * ιO (s : N) * ρ (ιO (g : N)) = 1 := by
  let := fixedPlaceStar q e
  let ι : N →+* M := ιO
  have hinj : Function.Injective ι := fun _ _ h =>
    Matrix.ext fun i j => Subtype.ext (congrArg (fun Z : M => Z i j) h)
  have hs' : G.gram⁻¹ * star s * G.gram = s := by
    apply Units.ext
    apply hinj
    change ιO ((↑G.gram⁻¹ : N) * (s : N)ᴴ * (G.gram : N)) = ιO (s : N)
    exact (FixedPlaceIntegralGram.adjoint_integral q e G (s : N)).symm.trans hs
  let g := fixedPlaceAdjointNormalizer q e he G.gram s (Units.ext G.hermitian) hs'
  refine ⟨g.val, ?_⟩
  rw [FixedPlaceIntegralGram.adjoint_integral q e G, ← map_mul, ← map_mul]
  exact (congrArg (fun u : Nˣ => ι (u : N)) g.property).trans (map_one ι)

end Langlands.Shimura.KottwitzUnramified
