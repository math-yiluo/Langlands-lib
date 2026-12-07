import Langlands.HarmonicAnalysis.EulerPoincare.LieAlgebraFunctionStatement
import Langlands.HarmonicAnalysis.UnitConjugation.RayGermConstant

/-! # The elliptic identity germ on inner forms from Euler–Poincaré functions -/

noncomputable section

open Filter MeasureTheory Polynomial Langlands.CentralSimple Langlands.QuotientIntegration
open ValuativeRel
open scoped NNReal

namespace Langlands.HarmonicAnalysis.UnitConjugation

universe u

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

/-- Multiplying an algebraic element by a nonzero scalar `s` scales the roots of its minimal
polynomial by `s`. -/
theorem minpoly_smul_eq_scaleRoots {F T : Type*} [Field F] [Field T] [Algebra F T]
    [FiniteDimensional F T] (b : T) {s : F} (hs : s ≠ 0) :
    minpoly F (s • b) = (minpoly F b).scaleRoots s := by
  have hb : IsIntegral F b := Algebra.IsIntegral.isIntegral b
  have hsb : IsIntegral F (s • b) := Algebra.IsIntegral.isIntegral _
  have hmon : ((minpoly F b).scaleRoots s).Monic :=
    (monic_scaleRoots_iff s).mpr (minpoly.monic hb)
  have hroot : aeval (s • b) ((minpoly F b).scaleRoots s) = 0 := by
    rw [scaleRoots_aeval_smul, minpoly.aeval, smul_zero]
  have hdvd : minpoly F (s • b) ∣ (minpoly F b).scaleRoots s := minpoly.dvd F _ hroot
  have hroot' : aeval b ((minpoly F (s • b)).scaleRoots s⁻¹) = 0 := by
    have h := scaleRoots_aeval_smul (p := minpoly F (s • b)) (s • b) s⁻¹
    rw [smul_smul, inv_mul_cancel₀ hs, one_smul, minpoly.aeval, smul_zero] at h
    exact h
  have hmon' : ((minpoly F (s • b)).scaleRoots s⁻¹).Monic :=
    (monic_scaleRoots_iff _).mpr (minpoly.monic hsb)
  have hle : (minpoly F b).natDegree ≤ (minpoly F (s • b)).natDegree := by
    have h := natDegree_le_of_dvd (minpoly.dvd F _ hroot') hmon'.ne_zero
    rwa [natDegree_scaleRoots] at h
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hsb) hmon hdvd
    (by rwa [natDegree_scaleRoots])).symm

/-- Along a ray `t^{2k} b` with `|t| < 1`, the element is eventually integral over `𝒪[F]`: the
coefficients of its minimal polynomial lie in `𝒪[F]`. -/
theorem eventually_minpoly_coeff_mem_integer (F : Type u) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {T : Type*} [Field T] [Algebra F T]
    [FiniteDimensional F T] (b : T) (t : Fˣ)
    (ht : letI := LocalGalois.localNormedField F; ‖(t : F)‖ < 1) :
    ∀ᶠ k : ℕ in atTop, ∀ i, (minpoly F (((t ^ (2 * k) : Fˣ) : F) • b)).coeff i ∈ 𝒪[F] := by
  have hmem : letI := LocalGalois.localNormedField F; ∀ x : F, ‖x‖ ≤ 1 → x ∈ 𝒪[F] := by
    let := IsTopologicalAddGroup.rightUniformSpace F
    let := isUniformAddGroup_of_addCommGroup (G := F)
    let := LocalGalois.localRankOne F
    intro x hx
    exact (Valuation.mem_integer_iff _ _).mpr (Valued.toNormedField.norm_le_one_iff.mp hx)
  let := LocalGalois.localNormedField F
  set p := minpoly F b with hp
  have hpm : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral b)
  have htpow : Tendsto (fun k : ℕ => ‖(t : F)‖ ^ (2 * k)) atTop (nhds 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (t : F)) ht
    exact h.comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
  have hsmall : ∀ i : Fin p.natDegree,
      ∀ᶠ k : ℕ in atTop, ‖p.coeff i‖ * ‖(t : F)‖ ^ (2 * k) ≤ 1 := by
    intro i
    have h : Tendsto (fun k : ℕ => ‖p.coeff i‖ * ‖(t : F)‖ ^ (2 * k)) atTop (nhds 0) := by
      simpa using htpow.const_mul ‖p.coeff i‖
    exact (h.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)))
  have hle1 : ∀ᶠ k : ℕ in atTop, ‖(t : F)‖ ^ (2 * k) ≤ 1 :=
    Eventually.of_forall fun k => pow_le_one₀ (norm_nonneg _) ht.le
  filter_upwards [(Filter.eventually_all.mpr hsmall), hle1] with k hk hk1 i
  have hs : ((t ^ (2 * k) : Fˣ) : F) ≠ 0 := Units.ne_zero _
  rw [minpoly_smul_eq_scaleRoots b hs, ← hp, coeff_scaleRoots]
  rcases lt_trichotomy i p.natDegree with hi | hi | hi
  · apply hmem
    rw [norm_mul, norm_pow, Units.val_pow_eq_pow_val, norm_pow]
    have hNi : 1 ≤ p.natDegree - i := by omega
    calc ‖p.coeff i‖ * (‖(t : F)‖ ^ (2 * k)) ^ (p.natDegree - i)
        ≤ ‖p.coeff i‖ * ‖(t : F)‖ ^ (2 * k) := by
          gcongr
          exact pow_le_of_le_one (by positivity) hk1 (by omega)
      _ ≤ 1 := hk ⟨i, hi⟩
  · subst hi
    rw [Nat.sub_self, pow_zero, mul_one, hpm.coeff_natDegree]
    exact one_mem _
  · rw [coeff_eq_zero_of_natDegree_lt hi, zero_mul]
    exact zero_mem _

/-- The elliptic identity germ comparison on inner forms of `GL_n` follows from the existence of
Euler–Poincaré functions on their Lie algebras. -/
def InnerFormEllipticGermIdentityReductionStatement : Prop :=
  EulerPoincare.LieAlgebraEulerPoincareFunctionStatement.{u} →
    InnerFormEllipticGermIdentityStatement.{u}

/-- **The identity germ comparison from Euler–Poincaré functions.** If the Lie algebra of every
inner form of `GL_n` carries an Euler–Poincaré function as in
`LieAlgebraEulerPoincareFunctionStatement`, then equality of the orbital integrals of two tests
far along matching elliptic rays forces `f_A(0) = (-1)^{n-m} f_B(0)`. -/
theorem innerFormEllipticGermIdentityReduction :
    InnerFormEllipticGermIdentityReductionStatement.{u} := by
  intro hEP F _ _ _ _ _ A B _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    n m D _ _ eA eB hdeg T _ _ _ _ _ _ _ hT iA iB a b ha hb t ht ψ μT _
    X Y CA CB μCA _ _ μCB _ _ νA νB hνA hνB hμA hμB hA hB fA fB hray
  -- The matrix sizes are positive and `A` has reduced degree `n`.
  have hpos : ∀ {R S : Type u} [Ring R] [Algebra F R] [Nontrivial R] [Ring S] [Algebra F S]
      (j : ℕ), Nonempty (R ≃ₐ[F] Matrix (Fin j) (Fin j) S) → 0 < j := by
    intro R S _ _ _ _ _ j ⟨e⟩
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      exact absurd (e.injective (Subsingleton.elim (e 0) (e 1))) zero_ne_one
    · exact h0
  have hn : 0 < n := hpos n eA
  have hm : 0 < m := hpos m eB
  have hdegA : reducedDegree F A = n := by
    obtain ⟨e⟩ := eA
    show Nat.sqrt (Module.finrank F A) = n
    rw [e.toLinearEquiv.finrank_eq]
    simp [Module.finrank_matrix, Nat.sqrt_eq]
  obtain ⟨K, hK0, -, hKall⟩ := hEP F ψ n hn
  obtain ⟨gA, hgA0, hgA⟩ := hKall A n F eA hdegA
  obtain ⟨gB, hgB0, hgB⟩ := hKall B m D eB hdeg
  set V : ℝ := EulerPoincare.ellipticTorusCentralVolume F T μT
  -- The modulus of `t`.
  set r : ℝ := ((distribHaarChar F t : ℝ≥0) : ℝ)
  have hr0 : 0 < r := NNReal.coe_pos.mpr distribHaarChar_pos
  have hr1 : r < 1 := distribHaarChar_lt_one_of_norm_lt_one F t ht
  -- The Euler–Poincaré functions have constant ray integrals `V⁻¹`.
  have hrayA : ∀ᶠ k : ℕ in atTop,
      orbitalDistribution X νA hA (scalarDilation (t⁻¹ ^ (2 * k)) gA) * (V : ℂ) = 1 := by
    filter_upwards [eventually_minpoly_coeff_mem_integer F a t ht] with k hk
    have h := hgA T hT iA a ha μT μCA νA hνA hμA hA (t ^ (2 * k)) hk
    rwa [← inv_pow] at h
  have hrayB : ∀ᶠ k : ℕ in atTop,
      orbitalDistribution Y νB hB (scalarDilation (t⁻¹ ^ (2 * k)) gB) * (V : ℂ) = 1 := by
    filter_upwards [eventually_minpoly_coeff_mem_integer F b t ht] with k hk
    have h := hgB T hT iB b hb μT μCB νB hνB hμB hB (t ^ (2 * k)) hk
    rwa [← inv_pow] at h
  have hV : (V : ℂ) ≠ 0 := by
    obtain ⟨k, hk⟩ := hrayA.exists
    exact right_ne_zero_of_mul_eq_one hk
  have : IsSemisimpleRing A :=
    IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr (IsArtinianRing.of_finite F A)
  have : IsSemisimpleRing B :=
    IsSimpleRing.isSemisimpleRing_iff_isArtinianRing.mpr (IsArtinianRing.of_finite F B)
  let := IsModuleTopology.isTopologicalRing F A
  let := IsModuleTopology.isTopologicalRing F B
  let := IsModuleTopology.toContinuousSMul F A
  let := IsModuleTopology.toContinuousSMul F B
  obtain ⟨bX, hbX⟩ :=
    exists_rayGermConstant F A X (reducedTraceUnitHaar F A ψ) μCA νA hνA hA t ht
  obtain ⟨bY, hbY⟩ :=
    exists_rayGermConstant F B Y (reducedTraceUnitHaar F B ψ) μCB νB hνB hB t ht
  have hconstA : bX * gA 0 = (V : ℂ)⁻¹ := by
    obtain ⟨P, hP0, hP⟩ := hbX gA
    rw [← hP0]
    refine coeff_zero_eq_of_eventually_eval_eq_const hr0 hr1 ?_
    filter_upwards [hP, hrayA] with k h1 h2
    rw [← h1]
    exact eq_inv_of_mul_eq_one_left h2
  have hconstB : bY * gB 0 = (V : ℂ)⁻¹ := by
    obtain ⟨P, hP0, hP⟩ := hbY gB
    rw [← hP0]
    refine coeff_zero_eq_of_eventually_eval_eq_const hr0 hr1 ?_
    filter_upwards [hP, hrayB] with k h1 h2
    rw [← h1]
    exact eq_inv_of_mul_eq_one_left h2
  -- The given tests have equal germ polynomials.
  have hfg : bX * fA 0 = bY * fB 0 := by
    obtain ⟨PA, hPA0, hPA⟩ := hbX fA
    obtain ⟨PB, hPB0, hPB⟩ := hbY fB
    have hPQ : PA = PB := germDilationPolynomial_eq_of_eventually_eval_eq hr0 hr1
      (by
        filter_upwards [hPA, hPB, hray] with k h1 h2 h3
        rw [← h1, ← h2, h3])
    rw [← hPA0, ← hPB0, hPQ]
  -- Signs.
  have hVinv : (V : ℂ)⁻¹ ≠ 0 := inv_ne_zero hV
  have hbX0 : bX ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hconstA
    exact hVinv hconstA.symm
  have hsign : (-1 : ℂ) ^ ((n : ℤ) - m) =
      (-1 : ℂ) ^ (n - 1) * (-1 : ℂ) ^ (m - 1) := by
    have h1 : (-1 : ℂ) ^ (n - 1) = (-1 : ℂ) ^ ((n : ℤ) - 1) := by
      rw [← zpow_natCast, Nat.cast_sub (by omega), Nat.cast_one]
    have h2 : (-1 : ℂ) ^ (m - 1) = (-1 : ℂ) ^ ((m : ℤ) - 1) := by
      rw [← zpow_natCast, Nat.cast_sub (by omega), Nat.cast_one]
    rw [h1, h2, ← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    have h3 : (n : ℤ) - 1 + ((m : ℤ) - 1) = ((n : ℤ) - m) + 2 * ((m : ℤ) - 1) := by ring
    rw [h3, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
    norm_num
  have hsq : ∀ j : ℕ, (-1 : ℂ) ^ j * (-1 : ℂ) ^ j = 1 := fun j => by
    rw [← mul_pow]; norm_num
  -- `bX (-1)^{n-1} K = bY (-1)^{m-1} K`, so `bY = bX (-1)^{n-1} (-1)^{m-1}`.
  have hbY : bY = bX * ((-1 : ℂ) ^ (n - 1) * (-1 : ℂ) ^ (m - 1)) := by
    have h := hconstA.trans hconstB.symm
    rw [hgA0, hgB0] at h
    have h' : bX * (-1 : ℂ) ^ (n - 1) = bY * (-1 : ℂ) ^ (m - 1) := by
      have := h
      apply mul_right_cancel₀ hK0
      linear_combination this
    calc bY = bY * ((-1 : ℂ) ^ (m - 1) * (-1 : ℂ) ^ (m - 1)) := by rw [hsq, mul_one]
      _ = bX * ((-1 : ℂ) ^ (n - 1) * (-1 : ℂ) ^ (m - 1)) := by
        linear_combination (-1 : ℂ) ^ (m - 1) * h'.symm
  rw [hbY] at hfg
  apply mul_left_cancel₀ hbX0
  rw [hsign]
  linear_combination hfg

end Langlands.HarmonicAnalysis.UnitConjugation
