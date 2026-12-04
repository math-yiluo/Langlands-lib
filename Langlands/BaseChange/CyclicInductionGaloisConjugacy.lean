import Langlands.BaseChange.CyclicInductionCharpoly
import Langlands.BaseChange.CyclicInductionRegularFactor
import Langlands.BaseChange.CyclicSemilinearDeterminant
import Langlands.BaseChange.WeylDiscriminantEigenvalues
import Langlands.BaseChange.RegularSemisimpleOrbit

/-!
# Galois conjugation and the restriction embedding of cyclic automorphic induction

Let `E/F` be a cyclic extension of degree `d` with generator `σ`, `b` an `F`-basis of `E` and
`ι = restrictionEmbedding b m : GL_m(E) → GL_{md}(F)`.

* If the characteristic polynomial of `s ∈ GL_m(E)` is irreducible over `E` and `ι s` is regular
  semisimple, every `γ' ∈ GL_m(E)` with `ι γ'` conjugate to `ι s` in `GL_{md}(F)` is conjugate in
  `GL_m(E)` to a Galois conjugate `σ^e(s)` (`exists_conj_entrywiseAut_of_restriction_conj`).
* The entrywise action of `τ ∈ Gal(E/F)` is induced on `GL_{md}(F)` by conjugation by the matrix
  `restrictionGaloisMatrix b τ m` of the coordinatewise action of `τ` on `E^m`, whose
  determinant is `(-1)^{m(d-1)}` for `τ = σ` (`det_restrictionGaloisMatrix`).
* The transfer factor of Henniart–Herb satisfies `Δ(σ^e γ) = κ(ε)^e Δ(γ)` with
  `ε = (-1)^{m(d-1)}` (`inductionTransferFactor_entrywiseAut_pow`).

See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open _root_.Polynomial Langlands.JacquetLanglands

universe u v w

section Conjugacy

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
variable {σ : E ≃ₐ[F] E} {d m : ℕ}

/-- The characteristic polynomial of an entrywise Galois conjugate is the Galois conjugate of
the characteristic polynomial. -/
theorem charpoly_entrywiseAut (τ : E ≃ₐ[F] E) (γ : GeneralLinear m E) :
    (entrywiseAut τ m γ : Matrix (Fin m) (Fin m) E).charpoly =
      (γ : Matrix (Fin m) (Fin m) E).charpoly.map (τ : E →+* E) :=
  Matrix.charpoly_map _ _

/-- Over `E`, the characteristic polynomial of `ι γ` is the product of the characteristic
polynomials of the Galois conjugates of `γ`. -/
theorem charpoly_restrictionEmbedding_map (h : IsCyclicAlgebra σ d)
    (b : Module.Basis (Fin d) F E) (γ : GeneralLinear m E) :
    (restrictionEmbedding b m γ : Matrix (Fin (m * d)) (Fin (m * d)) F).charpoly.map
        (algebraMap F E) =
      ∏ i : Fin d, (entrywiseAut (σ ^ (i : ℕ)) m γ : Matrix (Fin m) (Fin m) E).charpoly := by
  rw [restrictionEmbedding_val, charpoly_restrictionMatrixAlgHom h]
  rfl

/-- If `ι γ'` and `ι s` have the same characteristic polynomial and that of `s` is irreducible
over `E`, then the characteristic polynomial of `γ'` is that of a Galois conjugate of `s`. -/
theorem exists_charpoly_eq_entrywiseAut (h : IsCyclicAlgebra σ d)
    (b : Module.Basis (Fin d) F E) (hm : 0 < m) {s γ' : GeneralLinear m E}
    (hirr : Irreducible (s : Matrix (Fin m) (Fin m) E).charpoly)
    (hchar : (restrictionEmbedding b m γ' : Matrix (Fin (m * d)) (Fin (m * d)) F).charpoly =
      (restrictionEmbedding b m s : Matrix (Fin (m * d)) (Fin (m * d)) F).charpoly) :
    ∃ e : Fin d, (γ' : Matrix (Fin m) (Fin m) E).charpoly =
      (entrywiseAut (σ ^ (e : ℕ)) m s : Matrix (Fin m) (Fin m) E).charpoly := by
  classical
  set P : Fin d → E[X] := fun i =>
    (entrywiseAut (σ ^ (i : ℕ)) m s : Matrix (Fin m) (Fin m) E).charpoly with hPdef
  have hPirr (i : Fin d) : Irreducible (P i) := by
    rw [hPdef]
    dsimp only
    rw [charpoly_entrywiseAut]
    exact (MulEquiv.irreducible_iff
      (Polynomial.mapEquiv (((σ ^ (i : ℕ) : E ≃ₐ[F] E) : E ≃+* E)))).mpr hirr
  have hdvd : (γ' : Matrix (Fin m) (Fin m) E).charpoly ∣ ∏ i, P i := by
    rw [hPdef, ← charpoly_restrictionEmbedding_map h, ← hchar,
      charpoly_restrictionEmbedding_map h]
    let i0 : Fin d := ⟨0, h.pos⟩
    refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ i0))
    have h0 : entrywiseAut (σ ^ ((i0 : Fin d) : ℕ)) m γ' = γ' := by
      ext j k
      simp [i0]
    rw [h0]
  have hmonic : (γ' : Matrix (Fin m) (Fin m) E).charpoly.Monic := Matrix.charpoly_monic _
  have hdeg : (γ' : Matrix (Fin m) (Fin m) E).charpoly.natDegree = m := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hnu : ¬ IsUnit (γ' : Matrix (Fin m) (Fin m) E).charpoly := by
    intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  obtain ⟨R, hR, hRdvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu hmonic.ne_zero
  obtain ⟨e, -, he⟩ := (hR.prime.dvd_finsetProd_iff P).mp (hRdvd.trans hdvd)
  have hassoc : Associated R (P e) := hR.associated_of_dvd (hPirr e) he
  have hPdvd : P e ∣ (γ' : Matrix (Fin m) (Fin m) E).charpoly := hassoc.symm.dvd.trans hRdvd
  refine ⟨e, ?_⟩
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (Matrix.charpoly_monic _) hmonic hPdvd
  rw [hdeg, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]

/-- Henniart–Herb, §8.12: if the characteristic polynomial of `s` is irreducible over `E` and
`ι s` is regular semisimple, every `γ'` with `ι γ'` conjugate to `ι s` is conjugate in `GL_m(E)`
to a Galois conjugate of `s`. -/
theorem exists_conj_entrywiseAut_of_restriction_conj (h : IsCyclicAlgebra σ d)
    (b : Module.Basis (Fin d) F E) (hm : 0 < m) {s γ' : GeneralLinear m E}
    (hirr : Irreducible (s : Matrix (Fin m) (Fin m) E).charpoly)
    (hs : IsRegularSemisimple (restrictionEmbedding b m s))
    {x : GeneralLinear (m * d) F}
    (hx : restrictionEmbedding b m γ' = x⁻¹ * restrictionEmbedding b m s * x) :
    ∃ (e : Fin d) (k : GeneralLinear m E), γ' = k⁻¹ * entrywiseAut (σ ^ (e : ℕ)) m s * k := by
  have hchar : (restrictionEmbedding b m γ' : Matrix (Fin (m * d)) (Fin (m * d)) F).charpoly =
      (restrictionEmbedding b m s : Matrix (Fin (m * d)) (Fin (m * d)) F).charpoly := by
    rw [hx]
    simpa only [Units.val_mul, Matrix.coe_units_inv] using
      Matrix.charpoly_units_conj' x (restrictionEmbedding b m s).val
  obtain ⟨e, he⟩ := exists_charpoly_eq_entrywiseAut h b hm hirr hchar
  have hsep : (entrywiseAut (σ ^ (e : ℕ)) m s : Matrix (Fin m) (Fin m) E).charpoly.Separable := by
    have hS : ((restrictionEmbedding b m s : Matrix (Fin (m * d)) (Fin (m * d)) F).charpoly.map
        (algebraMap F E)).Separable := (show (restrictionEmbedding b m s :
          Matrix (Fin (m * d)) (Fin (m * d)) F).charpoly.Separable from hs).map
    rw [charpoly_restrictionEmbedding_map h] at hS
    exact hS.of_dvd (Finset.dvd_prod_of_mem _ (Finset.mem_univ e))
  obtain ⟨g, hg⟩ := exists_matrix_conj_of_charpoly_eq_of_separable _ _ hsep he
  refine ⟨e, g⁻¹, ?_⟩
  apply Units.ext
  rw [← hg]
  simp only [Units.val_mul, inv_inv]

end Conjugacy

section Charpoly

/-- Conjugate elements of `GL_n(K)` have the same characteristic polynomial. -/
theorem charpoly_glConj {K : Type w} [Field K] {n : ℕ} (a g : GeneralLinear n K) :
    ((a⁻¹ * g * a : GeneralLinear n K) : Matrix (Fin n) (Fin n) K).charpoly =
      (g : Matrix (Fin n) (Fin n) K).charpoly := by
  simpa only [Units.val_mul, Matrix.coe_units_inv] using Matrix.charpoly_units_conj' a g.val

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E] {m : ℕ}

/-- Irreducibility of the characteristic polynomial is preserved by the entrywise action of a
Galois automorphism. -/
theorem irreducible_charpoly_entrywiseAut_iff (τ : E ≃ₐ[F] E) (g : GeneralLinear m E) :
    Irreducible (entrywiseAut τ m g : Matrix (Fin m) (Fin m) E).charpoly ↔
      Irreducible (g : Matrix (Fin m) (Fin m) E).charpoly := by
  rw [charpoly_entrywiseAut]
  exact MulEquiv.irreducible_iff (Polynomial.mapEquiv (τ : E ≃+* E))

end Charpoly

section Galois

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
variable {σ : E ≃ₐ[F] E} {d m : ℕ}

theorem coordinateFieldAut_mul (τ₁ τ₂ : E ≃ₐ[F] E) :
    coordinateFieldAut (τ₁ * τ₂) (Fin m) =
      coordinateFieldAut τ₁ (Fin m) * coordinateFieldAut τ₂ (Fin m) := by
  apply LinearMap.ext
  intro x
  funext i
  simp [AlgEquiv.mul_apply]

theorem coordinateFieldAut_one : coordinateFieldAut (1 : E ≃ₐ[F] E) (Fin m) = 1 := by
  apply LinearMap.ext
  intro x
  funext i
  simp

/-- Coordinatewise Galois action intertwines a matrix with its entrywise conjugate. -/
theorem toLin'_map_mul_coordinateFieldAut (τ : E ≃ₐ[F] E) (A : Matrix (Fin m) (Fin m) E) :
    (Matrix.toLinAlgEquiv' (A.map (τ : E → E))).restrictScalars F * coordinateFieldAut τ (Fin m) =
      coordinateFieldAut τ (Fin m) * (Matrix.toLinAlgEquiv' A).restrictScalars F := by
  apply LinearMap.ext
  intro x
  funext i
  change (Matrix.mulVec (A.map (τ : E → E)) (fun j => τ (x j))) i = τ ((Matrix.mulVec A x) i)
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul]

/-- The matrix, in the basis `restrictionColumnBasis b` of `E^m` over `F`, of the coordinatewise
action of `τ`. -/
def restrictionGaloisMatrix (b : Module.Basis (Fin d) F E) (τ : E ≃ₐ[F] E) (m : ℕ) :
    Matrix (Fin (m * d)) (Fin (m * d)) F :=
  LinearMap.toMatrixAlgEquiv (restrictionColumnBasis (m := m) b) (coordinateFieldAut τ (Fin m))

theorem restrictionGaloisMatrix_mul (b : Module.Basis (Fin d) F E) (τ₁ τ₂ : E ≃ₐ[F] E) :
    restrictionGaloisMatrix b (τ₁ * τ₂) m =
      restrictionGaloisMatrix b τ₁ m * restrictionGaloisMatrix b τ₂ m := by
  rw [restrictionGaloisMatrix, coordinateFieldAut_mul, map_mul]
  rfl

theorem restrictionGaloisMatrix_one (b : Module.Basis (Fin d) F E) :
    restrictionGaloisMatrix b (1 : E ≃ₐ[F] E) m = 1 := by
  rw [restrictionGaloisMatrix, coordinateFieldAut_one, map_one]

/-- `restrictionGaloisMatrix b τ m` as an element of `GL_{md}(F)`. -/
def restrictionGaloisUnit (b : Module.Basis (Fin d) F E) (τ : E ≃ₐ[F] E) (m : ℕ) :
    GeneralLinear (m * d) F where
  val := restrictionGaloisMatrix b τ m
  inv := restrictionGaloisMatrix b τ⁻¹ m
  val_inv := by rw [← restrictionGaloisMatrix_mul, mul_inv_cancel, restrictionGaloisMatrix_one]
  inv_val := by rw [← restrictionGaloisMatrix_mul, inv_mul_cancel, restrictionGaloisMatrix_one]

@[simp] theorem restrictionGaloisUnit_val (b : Module.Basis (Fin d) F E) (τ : E ≃ₐ[F] E) :
    ((restrictionGaloisUnit b τ m : GeneralLinear (m * d) F) :
      Matrix (Fin (m * d)) (Fin (m * d)) F) = restrictionGaloisMatrix b τ m :=
  rfl

theorem restrictionGaloisUnit_mul (b : Module.Basis (Fin d) F E) (τ₁ τ₂ : E ≃ₐ[F] E) :
    restrictionGaloisUnit b (τ₁ * τ₂) m =
      restrictionGaloisUnit b τ₁ m * restrictionGaloisUnit b τ₂ m :=
  Units.ext (restrictionGaloisMatrix_mul b τ₁ τ₂)

theorem restrictionGaloisUnit_pow (b : Module.Basis (Fin d) F E) (τ : E ≃ₐ[F] E) (n : ℕ) :
    restrictionGaloisUnit b (τ ^ n) m = restrictionGaloisUnit b τ m ^ n := by
  induction n with
  | zero => exact Units.ext (by simp [restrictionGaloisMatrix_one])
  | succ n ih => rw [pow_succ, restrictionGaloisUnit_mul, ih, pow_succ]

/-- The entrywise action of `τ` on `GL_m(E)` is induced, through the restriction embedding, by
conjugation by `restrictionGaloisUnit b τ m`. -/
theorem restrictionEmbedding_entrywiseAut (b : Module.Basis (Fin d) F E) (τ : E ≃ₐ[F] E)
    (h : GeneralLinear m E) :
    restrictionEmbedding b m (entrywiseAut τ m h) =
      restrictionGaloisUnit b τ m * restrictionEmbedding b m h *
        (restrictionGaloisUnit b τ m)⁻¹ := by
  rw [eq_mul_inv_iff_mul_eq]
  apply Units.ext
  simp only [Units.val_mul, restrictionEmbedding_val, restrictionGaloisUnit_val,
    restrictionMatrixAlgHom_eq_toMatrix, restrictionGaloisMatrix]
  rw [← map_mul, ← map_mul]
  congr 1
  exact toLin'_map_mul_coordinateFieldAut τ h.val

end Galois

section Determinant

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
variable {σ : E ≃ₐ[F] E} {d m : ℕ}

private theorem restrictScalars_toLin'_scalar_algebraMap (t : F) :
    (Matrix.toLinAlgEquiv' (Matrix.scalar (Fin m) (algebraMap F E t))).restrictScalars F =
      t • (1 : Module.End F (Fin m → E)) := by
  apply LinearMap.ext
  intro x
  funext i
  change (Matrix.mulVec (Matrix.scalar (Fin m) (algebraMap F E t)) x) i = t • x i
  rw [Matrix.scalar_apply, Matrix.mulVec_diagonal, Algebra.smul_def]

/-- `det_F (1 - t σ) = (1 - t^d)^m` on `E^m`, for `t ∈ F`. -/
theorem det_one_sub_smul_coordinateFieldAut (h : IsCyclicAlgebra σ d) (t : F) :
    LinearMap.det (1 - t • coordinateFieldAut σ (Fin m)) = (1 - t ^ d) ^ m := by
  apply (algebraMap F E).injective
  have key := h.det_cyclicSemilinearDefect (Matrix.scalar (Fin m) (algebraMap F E t))
  rw [restrictScalars_toLin'_scalar_algebraMap, smul_mul_assoc, one_mul] at key
  rw [key]
  have hA (i : ℕ) : (Matrix.scalar (Fin m) (algebraMap F E t)).map (σ ^ i : E ≃ₐ[F] E) =
      Matrix.scalar (Fin m) (algebraMap F E t) := by
    ext j k
    rw [Matrix.map_apply]
    by_cases hjk : j = k
    · subst hjk
      rw [Matrix.scalar_apply, Matrix.diagonal_apply_eq]
      exact (σ ^ i).commutes t
    · rw [Matrix.scalar_apply, Matrix.diagonal_apply_ne _ hjk, map_zero]
  simp only [hA, List.map_const', List.prod_replicate, List.length_range]
  rw [← map_pow, ← map_one (Matrix.scalar (Fin m)), ← map_sub, Matrix.scalar_apply,
    Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp

/-- The characteristic polynomial over `F` of the coordinatewise action of a generator of
`Gal(E/F)` on `E^m` is `(X^d - 1)^m`. -/
theorem charpoly_coordinateFieldAut [Infinite F] [FiniteDimensional F E]
    (h : IsCyclicAlgebra σ d) :
    LinearMap.charpoly (coordinateFieldAut σ (Fin m)) = ((X : F[X]) ^ d - 1) ^ m := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_ (Set.finite_singleton (0 : F)).infinite_compl
  intro u hu
  simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hu
  simp only [Set.mem_ofPred_eq, LinearMap.eval_charpoly, eval_pow, eval_sub, eval_X, eval_one]
  have hsplit : algebraMap F (Module.End F (Fin m → E)) u - coordinateFieldAut σ (Fin m) =
      u • (1 - u⁻¹ • coordinateFieldAut σ (Fin m)) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hu, one_smul, Algebra.algebraMap_eq_smul_one]
  rw [hsplit, LinearMap.det_smul, det_one_sub_smul_coordinateFieldAut h,
    Module.finrank_pi_fintype]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, h.2.1]
  rw [mul_comm m d, pow_mul, ← mul_pow, mul_sub, mul_one, inv_pow,
    mul_inv_cancel₀ (pow_ne_zero _ hu)]

/-- The determinant of the matrix of the coordinatewise Galois action of the generator is
`(-1)^(m(d-1))`. -/
theorem det_restrictionGaloisMatrix [Infinite F] (h : IsCyclicAlgebra σ d)
    (b : Module.Basis (Fin d) F E) :
    (restrictionGaloisMatrix b σ m).det = (-1) ^ (m * (d - 1)) := by
  have : FiniteDimensional F E := h.1
  have hc : (restrictionGaloisMatrix b σ m).charpoly = ((X : F[X]) ^ d - 1) ^ m := by
    rw [← charpoly_coordinateFieldAut (m := m) h, restrictionGaloisMatrix]
    exact LinearMap.charpoly_toMatrix _ _
  rw [Matrix.det_eq_sign_charpoly_coeff, hc, coeff_zero_eq_eval_zero, eval_pow, eval_sub,
    eval_pow, eval_X, eval_one, zero_pow h.pos.ne', zero_sub, Fintype.card_fin, ← pow_add]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.pos.ne'
  rw [show m * (n + 1) + m = m * (n + 1 - 1) + 2 * m by simp; ring, pow_add,
    Even.neg_one_pow ⟨m, two_mul m⟩, mul_one]

/-- `restrictionGaloisUnit b σ m` has determinant `(-1)^(m(d-1))`. -/
theorem determinant_restrictionGaloisUnit [Infinite F] (h : IsCyclicAlgebra σ d)
    (b : Module.Basis (Fin d) F E) :
    ((GeneralLinear.determinant (restrictionGaloisUnit b σ m) : Fˣ) : F) =
      (-1) ^ (m * (d - 1)) := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, restrictionGaloisUnit_val,
    det_restrictionGaloisMatrix h]

end Determinant

section TransferFactor

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
variable {σ : E ≃ₐ[F] E} {d m : ℕ}

/-- The resultant product of a Galois conjugate `σ^e γ` is the Galois conjugate of the resultant
product of `γ`. -/
theorem cyclicResultantProduct_entrywiseAut_pow (γ : GeneralLinear m E) (e : ℕ) :
    cyclicResultantProduct σ d (entrywiseAut (σ ^ e) m γ) =
      (σ ^ e) (cyclicResultantProduct σ d γ) := by
  have hcomm (i : ℕ) : entrywiseAut (σ ^ i) m (entrywiseAut (σ ^ e) m γ) =
      entrywiseAut (σ ^ e) m (entrywiseAut (σ ^ i) m γ) := by
    rw [← entrywiseAut_mul_apply, ← entrywiseAut_mul_apply, ← pow_add, ← pow_add, add_comm]
  simp only [cyclicResultantProduct, hcomm, charpolyResultant_entrywiseAut, map_prod]

/-- `σ^e` multiplies the resultant product by `((-1)^(m(d-1)))^e`. -/
theorem pow_apply_cyclicResultantProduct (hσ : IsCyclicAlgebra σ d) (γ : GeneralLinear m E)
    (e : ℕ) :
    (σ ^ e) (cyclicResultantProduct σ d γ) =
      ((-1 : E) ^ (m * (d - 1))) ^ e * cyclicResultantProduct σ d γ := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, cyclicResultantProduct_map_generator hσ,
      map_pow, map_pow, map_neg, map_one, pow_succ]
    ring

open Classical in
/-- The second transfer factor is the character value at the base-field unit realizing
`e₀ Δ̃(γ)`. -/
theorem inductionTransferFactorTwo_eq_of_algebraMap (κ : Fˣ →* Circle) (e₀ : E)
    {γ : GeneralLinear m E} {a : Fˣ}
    (ha : algebraMap F E (a : F) = e₀ * cyclicResultantProduct σ d γ) :
    inductionTransferFactorTwo κ σ d e₀ γ = ((κ a : Circle) : ℂ) := by
  have hex : ∃ a : Fˣ, algebraMap F E (a : F) = e₀ * cyclicResultantProduct σ d γ := ⟨a, ha⟩
  rw [inductionTransferFactorTwo, dite_eq_left hex]
  congr 3
  apply Units.ext
  apply (algebraMap F E).injective
  rw [hex.choose_spec, ha]

/-- The sign `(-1)^(m(d-1))` as a unit of `F`. -/
abbrev inductionSign (m d : ℕ) : Fˣ := (-1) ^ (m * (d - 1))

/-- Henniart–Herb, §8.12: `Δ^{H,2}_G(σ^e γ) = κ((-1)^{m(d-1)})^e Δ^{H,2}_G(γ)`. -/
theorem inductionTransferFactorTwo_entrywiseAut_pow (hσ : IsCyclicAlgebra σ d)
    (κ : Fˣ →* Circle) (e₀ : E) (γ : GeneralLinear m E) (e : ℕ) :
    inductionTransferFactorTwo κ σ d e₀ (entrywiseAut (σ ^ e) m γ) =
      ((κ (inductionSign (F := F) m d) : Circle) : ℂ) ^ e *
        inductionTransferFactorTwo κ σ d e₀ γ := by
  classical
  have hsign : algebraMap F E ((inductionSign (F := F) m d : Fˣ) : F) =
      (-1 : E) ^ (m * (d - 1)) := by
    simp [inductionSign]
  have hc : cyclicResultantProduct σ d (entrywiseAut (σ ^ e) m γ) =
      algebraMap F E (((inductionSign (F := F) m d) ^ e : Fˣ) : F) *
        cyclicResultantProduct σ d γ := by
    rw [cyclicResultantProduct_entrywiseAut_pow, pow_apply_cyclicResultantProduct hσ,
      Units.val_pow_eq_pow_val, map_pow, hsign]
  by_cases hex : ∃ a : Fˣ, algebraMap F E (a : F) = e₀ * cyclicResultantProduct σ d γ
  · obtain ⟨a, ha⟩ := hex
    rw [inductionTransferFactorTwo_eq_of_algebraMap κ e₀ ha,
      inductionTransferFactorTwo_eq_of_algebraMap (a := inductionSign (F := F) m d ^ e * a) κ e₀
        (by rw [Units.val_mul, map_mul, ha, hc]; ring)]
    simp [map_mul, map_pow]
  · have hex' : ¬ ∃ a : Fˣ, algebraMap F E (a : F) =
        e₀ * cyclicResultantProduct σ d (entrywiseAut (σ ^ e) m γ) := by
      rintro ⟨a, ha⟩
      apply hex
      refine ⟨(inductionSign (F := F) m d ^ e)⁻¹ * a, ?_⟩
      have hu : algebraMap F E (((inductionSign (F := F) m d ^ e)⁻¹ : Fˣ) : F) *
          algebraMap F E ((inductionSign (F := F) m d ^ e : Fˣ) : F) = 1 := by
        rw [← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one]
      rw [Units.val_mul, map_mul, ha, hc]
      linear_combination (e₀ * cyclicResultantProduct σ d γ) * hu
    rw [inductionTransferFactorTwo, dite_eq_right hex', inductionTransferFactorTwo, dite_eq_right hex,
      mul_zero]

section Local

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The first transfer factor is invariant under Galois conjugation. -/
theorem inductionTransferFactorOne_entrywiseAut (b : Module.Basis (Fin d) F E)
    (τ : E ≃ₐ[F] E) (γ : GeneralLinear m E) :
    inductionTransferFactorOne b (entrywiseAut τ m γ) = inductionTransferFactorOne b γ := by
  have h1 : weylDiscriminant (restrictionEmbedding b m (entrywiseAut τ m γ)) =
      weylDiscriminant (restrictionEmbedding b m γ) := by
    rw [restrictionEmbedding_entrywiseAut, weylDiscriminant_conj]
  have h2 : weylDiscriminant (entrywiseAut τ m γ) = τ (weylDiscriminant γ) := by
    rw [show (τ (weylDiscriminant γ)) = (τ : E →+* E) (weylDiscriminant γ) from rfl,
      map_weylDiscriminant]
    rfl
  rw [inductionTransferFactorOne, inductionTransferFactorOne, h1, h2,
    Algebra.norm_eq_of_algEquiv]

/-- Henniart–Herb, §8.12: `Δ^H_G(σ^e γ) = κ((-1)^{m(d-1)})^e Δ^H_G(γ)`. -/
theorem inductionTransferFactor_entrywiseAut_pow (hσ : IsCyclicAlgebra σ d)
    (b : Module.Basis (Fin d) F E) (κ : Fˣ →* Circle) (e₀ : E) (γ : GeneralLinear m E)
    (e : ℕ) :
    inductionTransferFactor b κ σ e₀ (entrywiseAut (σ ^ e) m γ) =
      ((κ (inductionSign (F := F) m d) : Circle) : ℂ) ^ e *
        inductionTransferFactor b κ σ e₀ γ := by
  rw [inductionTransferFactor, inductionTransferFactor, inductionTransferFactorOne_entrywiseAut,
    inductionTransferFactorTwo_entrywiseAut_pow hσ]
  ring

end Local

end TransferFactor

end Langlands.BaseChange
