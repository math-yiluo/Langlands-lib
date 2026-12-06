import Langlands.Representation.NormalizedIntertwining.AffineRestriction
import Langlands.Representation.Plancherel.RationalUnramifiedLocalDivisibilityProof
import Langlands.Representation.Plancherel.UnramifiedStableLimit
import Langlands.Representation.Plancherel.PolynomialOperatorFactorDivision

/-! # Polynomial coordinates on the parameter torus -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Plancherel Plancherel.UnramifiedOperatorFamily

universe uF

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The value of an unramified parameter character at the uniformizer placed in the
coordinate `i`. -/
def parameterCoordinate (χ : ParameterCharacter T ι) (i : ι) : ℂˣ :=
  letI := T.topology
  χ.val (Pi.mulSingle i T.uniformizerUnit)

omit [Fintype ι] in
theorem parameterCharacter_mulSingle (χ : ParameterCharacter T ι) (i : ι) (a : F.Carrierˣ) :
    letI := T.topology
    χ.val (Pi.mulSingle i a) = T.unramifiedCharacter (parameterCoordinate T χ i) a := by
  let := T.topology
  let φ : F.Carrierˣ →* ℂˣ :=
    χ.val.toMonoidHom.comp (MonoidHom.mulSingle (fun _ : ι => F.Carrierˣ) i)
  have hφ : T.IsUnramifiedCharacter φ := by
    intro a ha
    exact χ.property (show Pi.mulSingle i a ∈ commonNormKernel (parameterNorms T ι) by
      rw [mem_commonNormKernel]
      intro j
      by_cases h : j = i
      · subst h
        change T.normalizedAbsUnits ((Pi.mulSingle j a : ι → F.Carrierˣ) j) = 1
        rw [Pi.mulSingle_eq_same]
        exact ha
      · change T.normalizedAbsUnits ((Pi.mulSingle i a : ι → F.Carrierˣ) j) = 1
        rw [Pi.mulSingle_eq_of_ne h, map_one])
  exact DFunLike.congr_fun (T.eq_unramifiedCharacter φ hφ) a

/-- An unramified parameter character is the product of the integer powers of its
coordinates given by the valuations of the entries. -/
theorem parameterCharacter_eq_prod (χ : ParameterCharacter T ι) (x : ι → F.Carrierˣ) :
    letI := T.topology
    ((χ.val x : ℂˣ) : ℂ) =
      ∏ i, ((parameterCoordinate T χ i : ℂˣ) : ℂ) ^ T.ord ((x i : F.Carrier)) := by
  let := T.topology
  have hx : χ.val x = χ.val (∏ i, Pi.mulSingle i (x i)) := by
    rw [Finset.univ_prod_mulSingle x]
  rw [hx, map_prod, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [parameterCharacter_mulSingle, T.unramifiedCharacter_apply, Units.val_zpow_eq_zpow_val]

/-- The point `(q^{-t_i})_i` of the complex torus attached to a parameter `t`. -/
def parameterSpectral (t : ι → ℂ) : ι → ℂ :=
  fun i => Complex.exp (-(t i) * (Real.log (T.residueCardinality : ℝ) : ℂ))

theorem coe_parameterCoordinate_parameterPoint (t : ι → ℂ) (i : ι) :
    (parameterCoordinate T (parameterPoint T t) i : ℂ) = parameterSpectral T t i := by
  let := T.topology
  change ((parameterCharacter T t (Pi.mulSingle i T.uniformizerUnit) : ℂˣ) : ℂ) = _
  rw [parameterCharacter_val, parameterSpectral]
  congr 1
  rw [Finset.sum_eq_single i]
  · rw [Pi.mulSingle_eq_same, T.uniformizerUnit_val, T.ord_uniformizer, Int.cast_one, one_mul]
  · intro j _ hj
    rw [Pi.mulSingle_eq_of_ne hj, Units.val_one, T.ord_one, Int.cast_zero, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ i) h

private def parameterUniformizerEvaluation :
    letI := T.topology
    (ι → F.Carrierˣ) →* RegularFunction T ι :=
  letI := T.topology
  { toFun := unramifiedEvaluationRegular (parameterNorms T ι)
    map_one' := unramifiedEvaluationRegular_one _
    map_mul' := unramifiedEvaluationRegular_mul _ }

/-- The coordinate `χ ↦ χ(ϖ e_i)` as a unit of the regular algebra; its inverse is the
evaluation at the inverse uniformizer. -/
def parameterRegularCoordinate (i : ι) : (RegularFunction T ι)ˣ :=
  Units.map (parameterUniformizerEvaluation T) (toUnits (Pi.mulSingle i T.uniformizerUnit))

omit [Fintype ι] in
theorem parameterRegularCoordinate_val (i : ι) (χ : ParameterCharacter T ι) :
    ((parameterRegularCoordinate T i : RegularFunction T ι)).val χ =
      (parameterCoordinate T χ i : ℂ) := by
  let := T.topology
  change (unramifiedEvaluationRegular (parameterNorms T ι) (Pi.mulSingle i T.uniformizerUnit)).val χ =
    _
  rw [unramifiedEvaluationRegular_apply]
  rfl

omit [Fintype ι] in
theorem parameterRegularCoordinate_inv_val (i : ι) (χ : ParameterCharacter T ι) :
    (((parameterRegularCoordinate T i)⁻¹ : (RegularFunction T ι)ˣ) : RegularFunction T ι).val χ =
      ((parameterCoordinate T χ i : ℂ))⁻¹ := by
  let := T.topology
  have h : ((parameterRegularCoordinate T i : RegularFunction T ι) *
      (((parameterRegularCoordinate T i)⁻¹ : (RegularFunction T ι)ˣ) :
        RegularFunction T ι)).val χ = 1 := by
    rw [Units.mul_inv]
    rfl
  change (parameterRegularCoordinate T i : RegularFunction T ι).val χ *
      (((parameterRegularCoordinate T i)⁻¹ : (RegularFunction T ι)ˣ) :
        RegularFunction T ι).val χ = 1 at h
  rw [parameterRegularCoordinate_val, mul_comm] at h
  exact eq_inv_of_mul_eq_one_left h

/-- Substitution of the regular coordinates into a complex polynomial. -/
def parameterPolynomialEval : MvPolynomial ι ℂ →ₐ[ℂ] RegularFunction T ι :=
  MvPolynomial.aeval fun i => (parameterRegularCoordinate T i : RegularFunction T ι)

omit [Fintype ι] in
theorem parameterPolynomialEval_val (R : MvPolynomial ι ℂ) (χ : ParameterCharacter T ι) :
    (parameterPolynomialEval T R).val χ =
      MvPolynomial.eval (fun i => (parameterCoordinate T χ i : ℂ)) R := by
  let := T.topology
  let E := Plancherel.UnramifiedOperatorFamily.regularEval χ
  change E (parameterPolynomialEval T R) = _
  rw [← AlgHom.comp_apply, parameterPolynomialEval, MvPolynomial.comp_aeval]
  have hf : (fun i => E (parameterRegularCoordinate T i : RegularFunction T ι)) =
      fun i => (parameterCoordinate T χ i : ℂ) :=
    funext fun i => parameterRegularCoordinate_val T i χ
  rw [hf]
  rfl

theorem regularEval_parameterPolynomialEval (R : MvPolynomial ι ℂ) (t : ι → ℂ) :
    regularEval T (parameterPolynomialEval T R) t =
      MvPolynomial.eval (parameterSpectral T t) R := by
  change (parameterPolynomialEval T R).val (parameterPoint T t) = _
  rw [parameterPolynomialEval_val]
  exact congrArg (fun f => MvPolynomial.eval f R)
    (funext fun i => coe_parameterCoordinate_parameterPoint T t i)

private theorem zpow_mul_pow_toNat_neg (c : ℂ) (hc : c ≠ 0) (k : ℤ) :
    c ^ k * c ^ (-k).toNat = c ^ k.toNat := by
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hc]
  congr 1
  omega

/-- Multiplication by a monomial in the coordinates turns every regular function into a
polynomial in the coordinates. -/
theorem exists_parameterPolynomial (b : RegularFunction T ι) :
    ∃ (M : ι → ℕ) (R : MvPolynomial ι ℂ), ∀ χ : ParameterCharacter T ι,
      b.val χ * ∏ i, (parameterCoordinate T χ i : ℂ) ^ M i =
        MvPolynomial.eval (fun i => (parameterCoordinate T χ i : ℂ)) R := by
  let := T.topology
  obtain ⟨b, hb⟩ := b
  change b ∈ Algebra.adjoin ℂ (Set.range (unramifiedEvaluation (parameterNorms T ι))) at hb
  induction hb using Algebra.adjoin_induction with
  | mem f hf =>
      obtain ⟨x, rfl⟩ := hf
      refine ⟨fun i => (-(T.ord ((x i : F.Carrier)))).toNat,
        ∏ i, MvPolynomial.X i ^ (T.ord ((x i : F.Carrier))).toNat, fun χ => ?_⟩
      change ((χ.val x : ℂˣ) : ℂ) * _ = _
      rw [parameterCharacter_eq_prod, ← Finset.prod_mul_distrib, MvPolynomial.eval_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [map_pow, MvPolynomial.eval_X]
      exact zpow_mul_pow_toNat_neg _ (Units.ne_zero _) _
  | algebraMap c =>
      exact ⟨fun _ => 0, MvPolynomial.C c, fun χ => by
        simp only [pow_zero, Finset.prod_const_one, mul_one, MvPolynomial.eval_C]
        rfl⟩
  | add b c _ _ hb' hc' =>
      obtain ⟨M₁, R₁, h₁⟩ := hb'
      obtain ⟨M₂, R₂, h₂⟩ := hc'
      refine ⟨M₁ + M₂, R₁ * ∏ i, MvPolynomial.X i ^ M₂ i + R₂ * ∏ i, MvPolynomial.X i ^ M₁ i,
        fun χ => ?_⟩
      change (b χ + c χ) * _ = _
      simp only [map_add, map_mul, MvPolynomial.eval_prod, map_pow, MvPolynomial.eval_X,
        ← h₁ χ, ← h₂ χ, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      ring
  | mul b c _ _ hb' hc' =>
      obtain ⟨M₁, R₁, h₁⟩ := hb'
      obtain ⟨M₂, R₂, h₂⟩ := hc'
      refine ⟨M₁ + M₂, R₁ * R₂, fun χ => ?_⟩
      change (b χ * c χ) * _ = _
      simp only [map_mul, ← h₁ χ, ← h₂ χ, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
      ring

omit [DecidableEq ι] in
/-- The map `t ↦ (q^{-t_i})_i` is open. -/
theorem isOpenMap_parameterSpectral : IsOpenMap (parameterSpectral T (ι := ι)) := by
  have hq : (1 : ℝ) < (T.residueCardinality : ℝ) := by
    exact_mod_cast T.residueCardinality_gt_one
  have hlog : (Real.log T.residueCardinality : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos hq).ne'
  have h1 : IsOpenMap fun z : ℂ => Complex.exp (-z * (Real.log (T.residueCardinality : ℝ) : ℂ)) := by
    have hlin : IsOpenMap fun z : ℂ => -z * (Real.log (T.residueCardinality : ℝ) : ℂ) := by
      have hh := (Homeomorph.mulRight₀ ((Real.log (T.residueCardinality : ℝ) : ℂ)) hlog).isOpenMap
      exact hh.comp (Homeomorph.neg ℂ).isOpenMap
    exact Complex.isOpenMap_exp.comp hlin
  exact IsOpenMap.piMap (fun _ => h1)
    (by rw [Filter.cofinite_eq_bot]; exact Filter.eventually_bot)

/-- Every unramified parameter character is the character `χ_t` of a complex parameter `t`:
take `t_i = -log(χ(ϖ e_i)) / log q`. -/
theorem parameterPoint_surjective : Function.Surjective (parameterPoint T (ι := ι)) := by
  intro χ
  let := T.topology
  have hq : (1 : ℝ) < (T.residueCardinality : ℝ) := by
    exact_mod_cast T.residueCardinality_gt_one
  have hlog : (Real.log (T.residueCardinality : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.log_pos hq).ne'
  refine ⟨fun i => -(Complex.log (parameterCoordinate T χ i : ℂ)) /
    (Real.log (T.residueCardinality : ℝ) : ℂ), ?_⟩
  have hc (i : ι) : (parameterCoordinate T (parameterPoint T (fun i =>
      -(Complex.log (parameterCoordinate T χ i : ℂ)) /
        (Real.log (T.residueCardinality : ℝ) : ℂ))) i : ℂ) = parameterCoordinate T χ i := by
    rw [coe_parameterCoordinate_parameterPoint, parameterSpectral, neg_div, neg_neg,
      div_mul_cancel₀ _ hlog, Complex.exp_log (Units.ne_zero _)]
  apply Subtype.ext
  apply ContinuousMonoidHom.ext
  intro x
  apply Units.ext
  rw [parameterCharacter_eq_prod T _ x, parameterCharacter_eq_prod T χ x]
  exact Finset.prod_congr rfl fun i _ => by rw [hc i]

/-- Two polynomial vector families on the parameter characters agree when they agree at the
parameter points after multiplication by a regular function with a nonzero value. The proof
uses continuity of `t ↦ b(χ_t)` and the density of the points where the factor does not
vanish, so no topology on the vector space is needed. -/
theorem polynomial_eq_of_parameter_smul_eq {W : Type*} [AddCommGroup W] [Module ℂ W]
    (d : RegularFunction T ι) (hd : ∃ t, regularEval T d t ≠ 0)
    {f g : ↥(Set.univ : Set (ParameterCharacter T ι)) → W}
    (hf : letI := T.topology; IsPolynomialOn Set.univ f)
    (hg : letI := T.topology; IsPolynomialOn Set.univ g)
    (he : ∀ t : ι → ℂ, regularEval T d t • f ⟨parameterPoint T t, Set.mem_univ _⟩ =
      regularEval T d t • g ⟨parameterPoint T t, Set.mem_univ _⟩) :
    f = g := by
  let := T.topology
  have hs (ℓ : W →ₗ[ℂ] ℂ) (t : ι → ℂ) :
      ℓ (f ⟨parameterPoint T t, Set.mem_univ _⟩) = ℓ (g ⟨parameterPoint T t, Set.mem_univ _⟩) := by
    obtain ⟨a, ha⟩ := (isPolynomialOn_scalar_iff _).mp (hf.linearMap ℓ)
    obtain ⟨a', ha'⟩ := (isPolynomialOn_scalar_iff _).mp (hg.linearMap ℓ)
    have hcont : Continuous fun t => regularEval T a t - regularEval T a' t :=
      continuousOn_univ.mp ((analyticOnNhd_regularEval T a).continuousOn.sub
        (analyticOnNhd_regularEval T a').continuousOn)
    have hext := Continuous.ext_on (dense_regularEval_ne_zero T d hd) hcont continuous_const
      (fun t' ht' => by
        have h := congrArg ℓ (he t')
        rw [map_smul, map_smul, ha, ha', smul_eq_mul, smul_eq_mul] at h
        exact sub_eq_zero.mpr (mul_left_cancel₀ ht' h))
    have h := congrFun hext t
    rw [ha, ha']
    exact sub_eq_zero.mp h
  funext z
  obtain ⟨t, ht⟩ := parameterPoint_surjective T z.val
  have hz : z = ⟨parameterPoint T t, Set.mem_univ _⟩ := Subtype.ext ht.symm
  subst hz
  apply Module.eval_apply_injective ℂ
  ext ℓ
  exact hs ℓ t

/-- A polynomial operator family on the parameter characters whose scalar tests are all
divisible by one regular function with a nonzero value is that function times a polynomial
operator family. -/
theorem exists_polynomial_operator_quotient_of_parameter_tests {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (d : RegularFunction T ι) (hd : ∃ t, regularEval T d t ≠ 0)
    (N : ↥(Set.univ : Set (ParameterCharacter T ι)) → V →ₗ[ℂ] W)
    (hN : letI := T.topology; IsPolynomialOperatorOn Set.univ N)
    (hdiv : ∀ (v : V) (ℓ : W →ₗ[ℂ] ℂ), ∃ a : RegularFunction T ι,
      ∀ z : (Set.univ : Set (ParameterCharacter T ι)), d.val z.val * a.val z.val = ℓ (N z v)) :
    ∃ Q : ↥(Set.univ : Set (ParameterCharacter T ι)) → V →ₗ[ℂ] W,
      (letI := T.topology; IsPolynomialOperatorOn Set.univ Q) ∧ ∀ z, N z = d.val z.val • Q z := by
  classical
  let := T.topology
  choose g hg hmul using fun v =>
    exists_polynomial_quotient_of_linear_tests d (fun z => N z v) (hN v) (hdiv v)
  have hadd (v w : V) : g (v + w) = fun z => g v z + g w z := by
    apply polynomial_eq_of_parameter_smul_eq T d hd (hg (v + w)) ((hg v).add (hg w))
    intro t
    have h1 := hmul (v + w) ⟨parameterPoint T t, Set.mem_univ _⟩
    have h2 := hmul v ⟨parameterPoint T t, Set.mem_univ _⟩
    have h3 := hmul w ⟨parameterPoint T t, Set.mem_univ _⟩
    dsimp only at h1 h2 h3 ⊢
    change d.val (parameterPoint T t) • _ = d.val (parameterPoint T t) • _
    rw [smul_add, ← h1, ← h2, ← h3, map_add]
  have hsmul (c : ℂ) (v : V) : g (c • v) = fun z => c • g v z := by
    have hpoly : IsPolynomialOn Set.univ (fun z => c • g v z) := by
      simpa only [LinearMap.smul_apply, LinearMap.id_apply] using
        (hg v).linearMap (c • (LinearMap.id : W →ₗ[ℂ] W))
    apply polynomial_eq_of_parameter_smul_eq T d hd (hg (c • v)) hpoly
    intro t
    have h1 := hmul (c • v) ⟨parameterPoint T t, Set.mem_univ _⟩
    have h2 := hmul v ⟨parameterPoint T t, Set.mem_univ _⟩
    dsimp only at h1 h2 ⊢
    change d.val (parameterPoint T t) • _ = d.val (parameterPoint T t) • _
    rw [smul_comm, ← h1, ← h2, map_smul]
  let Q : ↥(Set.univ : Set (ParameterCharacter T ι)) → V →ₗ[ℂ] W := fun z =>
    { toFun := fun v => g v z
      map_add' := fun v w => congrFun (hadd v w) z
      map_smul' := fun c v => congrFun (hsmul c v) z }
  refine ⟨Q, fun v => hg v, ?_⟩
  intro z
  ext v
  exact hmul v z

/-- If `b · ∏ c_i^{M_i} = R(c)` in the coordinates `c_i = χ(ϖ e_i)` and `R = q R'`, then `b` is
the coordinate polynomial `q` times a regular function `a` with `a · ∏ c_i^{M_i} = R'(c)`. -/
theorem exists_regular_quotient_of_dvd (b : RegularFunction T ι) (M : ι → ℕ)
    (R q R' : MvPolynomial ι ℂ) (hR : ∀ χ : ParameterCharacter T ι,
      b.val χ * ∏ i, (parameterCoordinate T χ i : ℂ) ^ M i =
        MvPolynomial.eval (fun i => (parameterCoordinate T χ i : ℂ)) R)
    (hqR : R = q * R') :
    ∃ a : RegularFunction T ι, b = parameterPolynomialEval T q * a ∧
      ∀ χ : ParameterCharacter T ι, a.val χ * ∏ i, (parameterCoordinate T χ i : ℂ) ^ M i =
        MvPolynomial.eval (fun i => (parameterCoordinate T χ i : ℂ)) R' := by
  let := T.topology
  let u : RegularFunction T ι :=
    ((∏ i, (parameterRegularCoordinate T i)⁻¹ ^ M i : (RegularFunction T ι)ˣ) :
      RegularFunction T ι)
  have hu (χ : ParameterCharacter T ι) :
      u.val χ = ∏ i, ((parameterCoordinate T χ i : ℂ))⁻¹ ^ M i := by
    change Plancherel.UnramifiedOperatorFamily.regularEval χ
      (((∏ i, (parameterRegularCoordinate T i)⁻¹ ^ M i : (RegularFunction T ι)ˣ) :
        RegularFunction T ι)) = _
    rw [Units.coe_prod, map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Units.val_pow_eq_pow_val, map_pow]
    congr 1
    exact parameterRegularCoordinate_inv_val T i χ
  have hcancel (χ : ParameterCharacter T ι) :
      (∏ i, (parameterCoordinate T χ i : ℂ) ^ M i) * u.val χ = 1 := by
    rw [hu, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => by
      rw [← mul_pow, mul_inv_cancel₀ (Units.ne_zero _), one_pow]
  refine ⟨parameterPolynomialEval T R' * u, ?_, fun χ => ?_⟩
  · apply Subtype.ext
    funext χ
    change b.val χ = (parameterPolynomialEval T q).val χ *
      ((parameterPolynomialEval T R').val χ * u.val χ)
    rw [parameterPolynomialEval_val, parameterPolynomialEval_val, ← mul_assoc,
      ← MvPolynomial.eval_mul, ← hqR, ← hR χ, mul_assoc, hcancel, mul_one]
  · change ((parameterPolynomialEval T R').val χ * u.val χ) * _ = _
    rw [mul_assoc, mul_comm (u.val χ), hcancel, mul_one, parameterPolynomialEval_val]

section Divisibility

variable {n : ℕ}

/-- Local divisibility for regular functions: if an irreducible polynomial in the coordinates
vanishes at `s ∈ U` and every zero of it in `U` is a zero of `b`, then the polynomial divides
`b` in the regular algebra. -/
theorem exists_regular_quotient_of_vanishing {q : MvPolynomial (Fin n) ℂ} (hq : Irreducible q)
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) {s : Fin n → ℂ} (hs : s ∈ U)
    (hqs : MvPolynomial.eval (parameterSpectral T s) q = 0) (b : RegularFunction T (Fin n))
    (hb : ∀ t ∈ U, MvPolynomial.eval (parameterSpectral T t) q = 0 → regularEval T b t = 0) :
    ∃ a : RegularFunction T (Fin n), b = parameterPolynomialEval T q * a := by
  obtain ⟨M, R, hR⟩ := exists_parameterPolynomial T b
  have hdvd : q ∣ R := by
    by_contra hnd
    obtain ⟨z, ⟨t, ht, rfl⟩, hqz, hRz⟩ := mvPolynomial_exists_zero_eval_ne_zero hq hnd
      (isOpenMap_parameterSpectral T U hU) ⟨s, hs, rfl⟩ hqs
    apply hRz
    have h := hR (parameterPoint T t)
    simp only [coe_parameterCoordinate_parameterPoint] at h
    rw [← h]
    change regularEval T b t * _ = 0
    rw [hb t ht hqz, zero_mul]
  obtain ⟨R', hR'⟩ := hdvd
  obtain ⟨a, ha, -⟩ := exists_regular_quotient_of_dvd T b M R q R' hR hR'
  exact ⟨a, ha⟩

end Divisibility

end Langlands.NormalizedIntertwining
