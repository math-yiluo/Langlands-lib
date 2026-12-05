import Langlands.BaseChange.RegularMatrixCentralizerAlgebraProof

/-!
# Commutants of regular semisimple matrices after extension of scalars

Let `F` be a field and `A` an `n × n` matrix over `F` whose characteristic polynomial is
separable. Every matrix over `F` commuting with `A` is a polynomial in `A` of degree `< n`
(`exists_eq_sum_pow_of_commute`, from `regularMatrixCentralizerAlgebra` and the
Cayley–Hamilton theorem). The same holds over every commutative `F`-algebra `R`: a matrix over
`R` commuting with the image of `A` is an `R`-linear combination of the images of
`1, A, …, A^{n-1}` (`exists_eq_sum_pow_of_commute_map`). The proof forms a projection `V ∘ P`
onto the span of the powers. The complement `id - V ∘ P` vanishes on the commutant and
therefore factors through the `F`-linear map `X ↦ X A - A X`. The proof extends this
factorization to `R` by linearity in the matrix entries. See `RegularCommutantBaseChange.md`.
-/

noncomputable section

open Polynomial

namespace Langlands.BaseChange

universe u v

variable {F : Type u} [Field F] {n : ℕ}

/-- Over a field, a matrix commuting with a matrix `A` with separable characteristic polynomial
is a linear combination of `1, A, …, A^{n-1}`. -/
theorem exists_eq_sum_pow_of_commute (A : Matrix (Fin n) (Fin n) F) (hA : A.charpoly.Separable)
    (B : Matrix (Fin n) (Fin n) F) (hB : Commute B A) :
    ∃ c : Fin n → F, B = ∑ k : Fin n, c k • A ^ (k : ℕ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨-, -, -, h⟩ := regularMatrixCentralizerAlgebra F n A hA
  obtain ⟨x, rfl⟩ := (h B).mpr hB
  obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective x
  refine ⟨fun k => (p %ₘ A.charpoly).coeff k, ?_⟩
  rw [charpolyRootEvaluation_mk]
  have hmod : aeval A p = aeval A (p %ₘ A.charpoly) := by
    conv_lhs => rw [← modByMonic_add_div p A.charpoly]
    simp [Matrix.aeval_self_charpoly]
  have hne : A.charpoly ≠ 1 := by
    intro h1
    have := Matrix.charpoly_natDegree_eq_dim A
    rw [h1, natDegree_one, Fintype.card_fin] at this
    omega
  have hdeg : (p %ₘ A.charpoly).natDegree < n := by
    have := natDegree_modByMonic_lt p A.charpoly_monic hne
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  rw [hmod, aeval_eq_sum_range' hdeg, Finset.sum_range]

section Extension

variable {R : Type v} [CommRing R] [Algebra F R]

local notation "φ" => algebraMap F R

/-- The `R`-linear extension of an `F`-linear endomorphism `T` of `n × n` matrices: a matrix
`Y` over `R` is sent to `∑ i j, Y i j • (T (single i j 1)).map φ`. -/
def matrixExtend (T : Matrix (Fin n) (Fin n) F →ₗ[F] Matrix (Fin n) (Fin n) F) :
    Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n) (Fin n) R where
  toFun Y := ∑ i, ∑ j, Y i j • (T (Matrix.single i j 1)).map φ
  map_add' Y Z := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c Y := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

theorem matrixExtend_apply (T : Matrix (Fin n) (Fin n) F →ₗ[F] Matrix (Fin n) (Fin n) F)
    (Y : Matrix (Fin n) (Fin n) R) :
    matrixExtend T Y = ∑ i, ∑ j, Y i j • (T (Matrix.single i j 1)).map φ := rfl

theorem map_smul_algebraMap (c : F) (X : Matrix (Fin n) (Fin n) F) :
    (c • X).map φ = φ c • X.map φ := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul]

theorem map_sum_algebraMap {ι : Type*} (s : Finset ι) (X : ι → Matrix (Fin n) (Fin n) F) :
    (∑ i ∈ s, X i).map φ = ∑ i ∈ s, (X i).map φ := by
  ext a b
  simp only [Matrix.map_apply, Matrix.sum_apply, map_sum]

theorem map_sub_algebraMap (X Z : Matrix (Fin n) (Fin n) F) :
    (X - Z).map φ = X.map φ - Z.map φ := by
  ext a b
  simp only [Matrix.map_apply, Matrix.sub_apply, map_sub]

/-- A matrix is the sum of its entries times the matrix units. -/
theorem matrix_eq_sum_smul_single {S : Type*} [CommRing S] (Y : Matrix (Fin n) (Fin n) S) :
    Y = ∑ i, ∑ j, Y i j • Matrix.single i j (1 : S) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
  simp only [Matrix.smul_single, smul_eq_mul, mul_one]

theorem matrixExtend_map (T : Matrix (Fin n) (Fin n) F →ₗ[F] Matrix (Fin n) (Fin n) F)
    (X : Matrix (Fin n) (Fin n) F) : matrixExtend T (X.map φ) = (T X).map φ := by
  conv_rhs => rw [matrix_eq_sum_smul_single X]
  simp only [map_sum, map_smul, map_sum_algebraMap, map_smul_algebraMap, matrixExtend_apply,
    Matrix.map_apply]

theorem matrixExtend_comp (T S : Matrix (Fin n) (Fin n) F →ₗ[F] Matrix (Fin n) (Fin n) F)
    (Y : Matrix (Fin n) (Fin n) R) :
    matrixExtend (T ∘ₗ S) Y = matrixExtend T (matrixExtend S Y) := by
  conv_rhs => rw [matrixExtend_apply S Y]
  simp only [map_sum, map_smul, matrixExtend_map]
  rfl

theorem matrixExtend_id (Y : Matrix (Fin n) (Fin n) R) :
    matrixExtend (F := F) LinearMap.id Y = Y := by
  conv_rhs => rw [matrix_eq_sum_smul_single Y]
  simp only [matrixExtend_apply, LinearMap.id_apply, Matrix.map_single, map_one]

theorem matrixExtend_sub (T S : Matrix (Fin n) (Fin n) F →ₗ[F] Matrix (Fin n) (Fin n) F)
    (Y : Matrix (Fin n) (Fin n) R) :
    matrixExtend (T - S) Y = matrixExtend T Y - matrixExtend S Y := by
  simp only [matrixExtend_apply, LinearMap.sub_apply, map_sub_algebraMap, smul_sub,
    Finset.sum_sub_distrib]

/-- The commutator map `X ↦ X A - A X` extends to `Y ↦ Y A' - A' Y`, `A'` the image of `A`. -/
theorem matrixExtend_commutator (A : Matrix (Fin n) (Fin n) F) (Y : Matrix (Fin n) (Fin n) R) :
    matrixExtend (LinearMap.mulRight F A - LinearMap.mulLeft F A) Y =
      Y * A.map φ - A.map φ * Y := by
  rw [matrixExtend_sub]
  conv_rhs => rw [matrix_eq_sum_smul_single Y]
  simp only [matrixExtend_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
    Matrix.map_mul, Matrix.map_single, map_one, Finset.sum_mul, Finset.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul]

/-- The linear combination of powers extends to the linear combination with extended
coefficients. -/
theorem matrixExtend_linearCombination (A : Matrix (Fin n) (Fin n) F)
    (P : Matrix (Fin n) (Fin n) F →ₗ[F] (Fin n → F)) (Y : Matrix (Fin n) (Fin n) R) :
    matrixExtend (Fintype.linearCombination F (fun k : Fin n => A ^ (k : ℕ)) ∘ₗ P) Y =
      ∑ k : Fin n, (∑ i, ∑ j, Y i j * φ (P (Matrix.single i j 1) k)) •
        (A ^ (k : ℕ)).map φ := by
  simp only [matrixExtend_apply, LinearMap.comp_apply, Fintype.linearCombination_apply,
    map_sum_algebraMap, map_smul_algebraMap, Finset.smul_sum, smul_smul, Finset.sum_smul]
  conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Over a commutative `F`-algebra `R`, a matrix commuting with the image of a matrix `A` over
`F` with separable characteristic polynomial is an `R`-linear combination of the images of
`1, A, …, A^{n-1}`. -/
theorem exists_eq_sum_pow_of_commute_map (A : Matrix (Fin n) (Fin n) F)
    (hA : A.charpoly.Separable) (Y : Matrix (Fin n) (Fin n) R)
    (hY : Commute Y (A.map φ)) :
    ∃ c : Fin n → R, Y = ∑ k : Fin n, c k • (A ^ (k : ℕ)).map φ := by
  let M := Matrix (Fin n) (Fin n) F
  let Φ : M →ₗ[F] M := LinearMap.mulRight F A - LinearMap.mulLeft F A
  let V : (Fin n → F) →ₗ[F] M := Fintype.linearCombination F (fun k : Fin n => A ^ (k : ℕ))
  have hker : LinearMap.ker Φ ≤ LinearMap.range V := by
    intro X hX
    have hc : Commute X A := by
      have h0 : X * A - A * X = 0 := hX
      exact sub_eq_zero.mp h0
    obtain ⟨c, hc⟩ := exists_eq_sum_pow_of_commute A hA X hc
    exact ⟨c, by rw [Fintype.linearCombination_apply, hc]⟩
  -- a projection onto the span of the powers, through the coefficients
  obtain ⟨σ, hσ⟩ := V.rangeRestrict.exists_rightInverse_of_surjective V.range_rangeRestrict
  obtain ⟨P, hP⟩ := LinearMap.exists_extend σ
  have hVP : ∀ X ∈ LinearMap.range V, V (P X) = X := by
    intro X hX
    have h1 : P X = σ ⟨X, hX⟩ := by
      rw [← hP]
      rfl
    have h2 := congrArg (fun g => (g ⟨X, hX⟩ : LinearMap.range V).val) hσ
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2
    rw [h1]
    exact h2
  let Ψ : M →ₗ[F] M := LinearMap.id - V ∘ₗ P
  have hΨ : LinearMap.ker Φ ≤ LinearMap.ker Ψ := by
    intro X hX
    change X - V (P X) = 0
    rw [hVP X (hker hX), sub_self]
  -- factor `Ψ` through `Φ`
  obtain ⟨τ, hτ⟩ := Φ.rangeRestrict.exists_rightInverse_of_surjective Φ.range_rangeRestrict
  obtain ⟨Λ, hΛ⟩ := LinearMap.exists_extend (Ψ ∘ₗ τ)
  have hfac : Ψ = Λ ∘ₗ Φ := by
    ext1 X
    have hτX : Φ (τ ⟨Φ X, X, rfl⟩) = Φ X := by
      have h2 := congrArg (fun g => (g ⟨Φ X, X, rfl⟩ : LinearMap.range Φ).val) hτ
      simp only [LinearMap.comp_apply, LinearMap.id_apply] at h2
      exact h2
    have hdiff : τ ⟨Φ X, X, rfl⟩ - X ∈ LinearMap.ker Φ := by
      rw [LinearMap.mem_ker, map_sub, hτX, sub_self]
    have hΨd := hΨ hdiff
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hΨd
    rw [LinearMap.comp_apply]
    have h3 : Λ (Φ X) = (Ψ ∘ₗ τ) ⟨Φ X, X, rfl⟩ := by
      rw [← hΛ]
      rfl
    rw [h3, LinearMap.comp_apply, hΨd]
  -- extend to `R`
  have hY0 : matrixExtend Φ Y = 0 := by
    rw [matrixExtend_commutator, hY.eq, sub_self]
  have hΨY : matrixExtend Ψ Y = 0 := by
    rw [hfac, matrixExtend_comp, hY0, map_zero]
  refine ⟨fun k => ∑ i, ∑ j, Y i j * φ (P (Matrix.single i j 1) k), ?_⟩
  have h := hΨY
  change matrixExtend (LinearMap.id - V ∘ₗ P) Y = 0 at h
  rw [matrixExtend_sub, matrixExtend_id, matrixExtend_linearCombination, sub_eq_zero] at h
  exact h

end Extension

end Langlands.BaseChange
