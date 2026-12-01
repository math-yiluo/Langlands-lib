import Langlands.Global.AdelicTruncatedEisensteinPairing

/-! # Finite linear combinations of unitary pairing expansions

A unitary pairing expansion for a standard index `Q` is a finite list of unitary exponents with
polynomial coefficients; it describes the exponential polynomial
`X ↦ ∑_λ e^{⟨λ, X⟩} P_λ(X)` on `𝔞_Q^G` in coroot coordinates. This module forms the finite
linear combination `∑_i a_i e_i` of such expansions (`UnitaryPairingExpansion.combination`): its
exponents are the union of the exponents of the `e_i`, and the coefficient of `λ` is the sum of
`a_i` times the coefficient of `λ` in `e_i` over the `i` that list `λ`. The values, the
regularized cone integrals and the regularized pairings of a combination are the same
combinations of those of the terms; the combination of regular expansions is regular. Its
exponent set, and a finite set containing the monomial supports of all its coefficients, depend
only on the terms `e_i` and not on the scalars; the actual supports can shrink when scalars vanish
or terms cancel.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {𝓕 : StandardParabolicFamily F G} {Q : StandardIndex F G 𝓕.i 𝓕.ν}

/-- **The finite linear combination** `∑_i a_i e_i` of unitary pairing expansions: the exponents
are the union of the exponents of the `e i`, and the coefficient of `λ` is the sum of
`a i • (e i).coefficient λ` over the `i` whose expansion lists `λ`. -/
def UnitaryPairingExpansion.combination {Ix : Type} [Fintype Ix] (a : Ix → ℂ)
    (e : Ix → 𝓕.UnitaryPairingExpansion Q) : 𝓕.UnitaryPairingExpansion Q where
  exponents := Finset.univ.biUnion fun i => (e i).exponents
  coefficient lam := ∑ i, if lam ∈ (e i).exponents then a i • (e i).coefficient lam else 0
  unitary lam hlam := by
    obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hlam
    exact (e i).unitary lam hi

/-- The exponents of a combination do not depend on the scalars. -/
theorem UnitaryPairingExpansion.exponents_combination {Ix : Type} [Fintype Ix] (a : Ix → ℂ)
    (e : Ix → 𝓕.UnitaryPairingExpansion Q) :
    (UnitaryPairingExpansion.combination a e).exponents =
      Finset.univ.biUnion fun i => (e i).exponents :=
  rfl

/-- The monomial coefficients of a combination. -/
theorem UnitaryPairingExpansion.coeff_coefficient_combination {Ix : Type} [Fintype Ix]
    (a : Ix → ℂ) (e : Ix → 𝓕.UnitaryPairingExpansion Q)
    (lam : ComplexCharacterParameter F (𝓕.P Q)) (mo : 𝓕.relativeSimpleRoots Q →₀ ℕ) :
    ((UnitaryPairingExpansion.combination a e).coefficient lam).coeff mo =
      ∑ i, if lam ∈ (e i).exponents then a i * ((e i).coefficient lam).coeff mo else 0 := by
  simp only [UnitaryPairingExpansion.combination, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [MvPolynomial.coeff_smul, smul_eq_mul]
  · rfl

/-- A combination of regular expansions is regular. -/
theorem UnitaryPairingExpansion.isRegular_combination {Ix : Type} [Fintype Ix] (a : Ix → ℂ)
    {e : Ix → 𝓕.UnitaryPairingExpansion Q} (he : ∀ i, (e i).IsRegular) :
    (UnitaryPairingExpansion.combination a e).IsRegular := by
  intro lam hlam α
  obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp hlam
  exact he i lam hi α

/-- If every coefficient of every listed exponent of every term has its monomials in `σ`, then
so has every coefficient of the combination. -/
theorem UnitaryPairingExpansion.support_coefficient_combination_subset {Ix : Type} [Fintype Ix]
    (a : Ix → ℂ) (e : Ix → 𝓕.UnitaryPairingExpansion Q)
    {σ : Finset (𝓕.relativeSimpleRoots Q →₀ ℕ)}
    (hσ : ∀ i, ∀ lam ∈ (e i).exponents, ((e i).coefficient lam).support ⊆ σ)
    (lam : ComplexCharacterParameter F (𝓕.P Q)) :
    ((UnitaryPairingExpansion.combination a e).coefficient lam).support ⊆ σ := by
  intro mo hmo
  by_contra hnot
  apply MvPolynomial.mem_support_iff.mp hmo
  rw [UnitaryPairingExpansion.coeff_coefficient_combination]
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs with hi
  · have h0 : ((e i).coefficient lam).coeff mo = 0 := by
      by_contra hne
      exact hnot (hσ i lam hi (MvPolynomial.mem_support_iff.mpr hne))
    rw [h0, mul_zero]
  · rfl

/-- Reindex a sum over the union of finitely many finite sets of terms that vanish off each set. -/
private theorem sum_biUnion_ite_mul {β : Type} {Ix : Type} [Fintype Ix] (s : Ix → Finset β)
    (a : Ix → ℂ) (f : Ix → β → ℂ) :
    ∑ b ∈ Finset.univ.biUnion s, ∑ i, (if b ∈ s i then a i * f i b else 0) =
      ∑ i, a i * ∑ b ∈ s i, f i b := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr (Finset.subset_biUnion_of_mem s (Finset.mem_univ i)),
    Finset.mul_sum]

/-- The value of a combination is the combination of the values. -/
theorem UnitaryPairingExpansion.eval_combination {Ix : Type} [Fintype Ix] (a : Ix → ℂ)
    (e : Ix → 𝓕.UnitaryPairingExpansion Q) (c : 𝓕.relativeSimpleRoots Q → ℝ) :
    (UnitaryPairingExpansion.combination a e).eval c = ∑ i, a i * (e i).eval c := by
  simp only [UnitaryPairingExpansion.eval]
  rw [← sum_biUnion_ite_mul (fun i => (e i).exponents) a]
  refine Finset.sum_congr rfl fun lam _ => ?_
  simp only [UnitaryPairingExpansion.combination, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]
    ring
  · rw [map_zero, mul_zero]

/-- The closed formula of the regularized integral over the negative orthant is additive in the
polynomial. -/
private theorem negativeOrthantRegularizedIntegral_add {σ : Type} [Fintype σ] (z : σ → ℂ)
    (P R : MvPolynomial σ ℂ) :
    negativeOrthantRegularizedIntegral z (P + R) =
      negativeOrthantRegularizedIntegral z P + negativeOrthantRegularizedIntegral z R := by
  have hsub (S : MvPolynomial σ ℂ) (s : Finset (σ →₀ ℕ)) (hs : S.support ⊆ s) :
      negativeOrthantRegularizedIntegral z S =
        ∑ k ∈ s, S.coeff k * ∏ α, orthantFactor (k α) (z α) := by
    refine Finset.sum_subset hs fun k _ hk => ?_
    rw [MvPolynomial.notMem_support_iff.mp hk, zero_mul]
  rw [hsub (P + R) (P.support ∪ R.support) MvPolynomial.support_add,
    hsub P (P.support ∪ R.support) Finset.subset_union_left,
    hsub R (P.support ∪ R.support) Finset.subset_union_right, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [AddMonoidAlgebra.coeff_add]
  exact add_mul _ _ _

/-- The closed formula of the regularized integral over the negative orthant is homogeneous in
the polynomial. -/
private theorem negativeOrthantRegularizedIntegral_smul' {σ : Type} [Fintype σ] (z : σ → ℂ)
    (b : ℂ) (P : MvPolynomial σ ℂ) :
    negativeOrthantRegularizedIntegral z (b • P) = b * negativeOrthantRegularizedIntegral z P := by
  by_cases h : b = 0
  · simp [h, negativeOrthantRegularizedIntegral]
  simp only [negativeOrthantRegularizedIntegral, MvPolynomial.support_smul_eq h,
    MvPolynomial.coeff_smul, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- The closed formula of the regularized integral over the negative orthant as a linear map of
the polynomial. -/
private def negativeOrthantRegularizedIntegralLinear {σ : Type} [Fintype σ] (z : σ → ℂ) :
    MvPolynomial σ ℂ →ₗ[ℂ] ℂ where
  toFun := negativeOrthantRegularizedIntegral z
  map_add' := negativeOrthantRegularizedIntegral_add z
  map_smul' b P := negativeOrthantRegularizedIntegral_smul' z b P

/-- The regularized cone integral of a combination is the combination of the regularized cone
integrals. -/
theorem UnitaryPairingExpansion.regularizedConeIntegral_combination {Ix : Type} [Fintype Ix]
    (a : Ix → ℂ) (e : Ix → 𝓕.UnitaryPairingExpansion Q) (Tp : V 𝓕.T) :
    (UnitaryPairingExpansion.combination a e).regularizedConeIntegral Tp =
      ∑ i, a i * (e i).regularizedConeIntegral Tp := by
  simp only [UnitaryPairingExpansion.regularizedConeIntegral]
  rw [← sum_biUnion_ite_mul (fun i => (e i).exponents) a]
  refine Finset.sum_congr rfl fun lam _ => ?_
  have hlin (P : MvPolynomial (𝓕.relativeSimpleRoots Q) ℂ) :
      negativeOrthantRegularizedIntegral (𝓕.corootValue Q lam) P =
        negativeOrthantRegularizedIntegralLinear (𝓕.corootValue Q lam) P := rfl
  simp only [UnitaryPairingExpansion.combination, polynomialShift, map_sum, hlin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [map_smul, map_smul, smul_eq_mul]
    simp only [← hlin]
    ring
  · rw [map_zero, map_zero, mul_zero]

/-- The regularized pairing of a combination is the combination of the regularized pairings. -/
theorem regularizedPairing_combination {Ix : Type} [Fintype Ix]
    (vol : StandardIndex F G 𝓕.i 𝓕.ν → ℝ) (a : Ix → ℂ)
    (e : Ix → ∀ Q : StandardIndex F G 𝓕.i 𝓕.ν, 𝓕.UnitaryPairingExpansion Q) (Tp : V 𝓕.T) :
    𝓕.regularizedPairing vol (fun Q => UnitaryPairingExpansion.combination a fun i => e i Q) Tp =
      ∑ i, a i * 𝓕.regularizedPairing vol (e i) Tp := by
  have : Finite (StandardIndex F G 𝓕.i 𝓕.ν) :=
    (𝓕.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots 𝓕.i 𝓕.ν).finite_subsets.to_subtype
  simp only [regularizedPairing, UnitaryPairingExpansion.regularizedConeIntegral_combination,
    Finset.mul_sum]
  rw [finsum_sum_comm _ _ fun _ _ => Set.toFinite _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_finsum]
  exact congrArg finsum (funext fun _ => by ring)

/-- The monomials of the coefficients of a combination lie in the union, over the terms and their
listed exponents, of the monomial supports of the coefficients. -/
theorem UnitaryPairingExpansion.support_coefficient_combination_subset_biUnion {Ix : Type}
    [Fintype Ix] (a : Ix → ℂ) (e : Ix → 𝓕.UnitaryPairingExpansion Q)
    (lam : ComplexCharacterParameter F (𝓕.P Q)) :
    ((UnitaryPairingExpansion.combination a e).coefficient lam).support ⊆
      Finset.univ.biUnion fun i => (e i).exponents.biUnion fun mu => ((e i).coefficient mu).support :=
  UnitaryPairingExpansion.support_coefficient_combination_subset a e
    (fun i mu hmu => fun _ hmo =>
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_biUnion.mpr ⟨mu, hmu, hmo⟩⟩) lam

/-- If the scalars depend integrably on a parameter, so does every monomial coefficient of every
coefficient of the combination. -/
theorem UnitaryPairingExpansion.integrable_coeff_coefficient_combination {Ix : Type} [Fintype Ix]
    (e : Ix → 𝓕.UnitaryPairingExpansion Q) {Ω : Type} [MeasurableSpace Ω] {mΩ : Measure Ω}
    {c : Ω → Ix → ℂ} (hc : ∀ i, Integrable (fun ω => c ω i) mΩ)
    (lam : ComplexCharacterParameter F (𝓕.P Q)) (mo : 𝓕.relativeSimpleRoots Q →₀ ℕ) :
    Integrable (fun ω => ((UnitaryPairingExpansion.combination (c ω) e).coefficient lam).coeff mo)
      mΩ := by
  simp only [UnitaryPairingExpansion.coeff_coefficient_combination]
  refine integrable_finsetSum _ fun i _ => ?_
  by_cases hi : lam ∈ (e i).exponents
  · simp only [hi, ite_true]
    exact (hc i).mul_const _
  · simp only [hi, ite_false]
    exact integrable_zero _ _ _

/-- Integrating the value of a combination in the scalars integrates the scalars. -/
theorem UnitaryPairingExpansion.integral_eval_combination {Ix : Type} [Fintype Ix]
    (e : Ix → 𝓕.UnitaryPairingExpansion Q) {Ω : Type} [MeasurableSpace Ω] {mΩ : Measure Ω}
    {c : Ω → Ix → ℂ} (hc : ∀ i, Integrable (fun ω => c ω i) mΩ)
    (x : 𝓕.relativeSimpleRoots Q → ℝ) :
    ∫ ω, (UnitaryPairingExpansion.combination (c ω) e).eval x ∂mΩ =
      ∑ i, (∫ ω, c ω i ∂mΩ) * (e i).eval x := by
  simp only [UnitaryPairingExpansion.eval_combination]
  rw [integral_finsetSum _ fun i _ => (hc i).mul_const _]
  exact Finset.sum_congr rfl fun i _ => integral_mul_const _ _

variable (𝓕) in
/-- **Finite combinations of unitary pairing expansions.** For a finite type `Ix` of terms:

1. the regularized pairing is linear: for scalars `a i` and families of expansions `e i Q`, the
   regularized pairing of the family `Q ↦ ∑_i a_i e_i Q` is `∑_i a_i` times the regularized pairing
   of `e i`;
2. for expansions `e i` of one index `Q` and arbitrary scalars `a`, the combination lists exactly
   the union of the exponents of the `e i`, it is regular when every `e i` is, and the monomials of
   its coefficients lie in the union of the monomial supports of the coefficients of the listed
   exponents of the `e i`; the exponent set and this bound on the supports depend only on the
   `e i`, not on `a` (the actual supports can shrink when scalars vanish or terms cancel);
3. if the scalars `c ω i` depend integrably on a parameter `ω` of a measure space, then so does
   every monomial coefficient of every coefficient of the combination with scalars `c ω`, and the
   integral of its value at every point is `∑_i (∫ c ω i dω)` times the value of `e i`. -/
def PairingExpansionCombinationStatement : Prop :=
  (∀ {Ix : Type} [Fintype Ix] (vol : StandardIndex F G 𝓕.i 𝓕.ν → ℝ) (a : Ix → ℂ)
      (e : Ix → ∀ Q : StandardIndex F G 𝓕.i 𝓕.ν, 𝓕.UnitaryPairingExpansion Q) (Tp : V 𝓕.T),
      𝓕.regularizedPairing vol (fun Q => UnitaryPairingExpansion.combination a fun i => e i Q) Tp =
        ∑ i, a i * 𝓕.regularizedPairing vol (e i) Tp) ∧
  (∀ (Q : StandardIndex F G 𝓕.i 𝓕.ν) {Ix : Type} [Fintype Ix] (a : Ix → ℂ)
      (e : Ix → 𝓕.UnitaryPairingExpansion Q),
      (UnitaryPairingExpansion.combination a e).exponents =
          (Finset.univ.biUnion fun i => (e i).exponents) ∧
        ((∀ i, (e i).IsRegular) → (UnitaryPairingExpansion.combination a e).IsRegular) ∧
        ∀ lam : ComplexCharacterParameter F (𝓕.P Q),
          ((UnitaryPairingExpansion.combination a e).coefficient lam).support ⊆
            Finset.univ.biUnion fun i =>
              (e i).exponents.biUnion fun mu => ((e i).coefficient mu).support) ∧
  ∀ (Q : StandardIndex F G 𝓕.i 𝓕.ν) {Ix : Type} [Fintype Ix]
    (e : Ix → 𝓕.UnitaryPairingExpansion Q) {Ω : Type} [MeasurableSpace Ω] (mΩ : Measure Ω)
    (c : Ω → Ix → ℂ), (∀ i, Integrable (fun ω => c ω i) mΩ) →
    (∀ (lam : ComplexCharacterParameter F (𝓕.P Q)) (mo : 𝓕.relativeSimpleRoots Q →₀ ℕ),
      Integrable
        (fun ω => ((UnitaryPairingExpansion.combination (c ω) e).coefficient lam).coeff mo) mΩ) ∧
    ∀ x : 𝓕.relativeSimpleRoots Q → ℝ,
      ∫ ω, (UnitaryPairingExpansion.combination (c ω) e).eval x ∂mΩ =
        ∑ i, (∫ ω, c ω i ∂mΩ) * (e i).eval x

/-- Proof of `PairingExpansionCombinationStatement` from the lemmas above. -/
theorem pairingExpansionCombination (𝓕 : StandardParabolicFamily F G) :
    𝓕.PairingExpansionCombinationStatement :=
  ⟨fun vol a e Tp => regularizedPairing_combination vol a e Tp,
    fun _ _ _ a e => ⟨UnitaryPairingExpansion.exponents_combination a e,
      UnitaryPairingExpansion.isRegular_combination a,
      UnitaryPairingExpansion.support_coefficient_combination_subset_biUnion a e⟩,
    fun _ _ _ e _ _ _ _ hc => ⟨UnitaryPairingExpansion.integrable_coeff_coefficient_combination e hc,
      UnitaryPairingExpansion.integral_eval_combination e hc⟩⟩

end Langlands.Global.StandardParabolicFamily
