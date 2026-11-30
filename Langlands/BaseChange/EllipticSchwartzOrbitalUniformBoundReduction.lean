import Langlands.BaseChange.EllipticHeckeOrbitalLocalConstancyStatement
import Langlands.BaseChange.EllipticSchwartzOrbitalNearbyFinitenessStatement
import Langlands.BaseChange.EllipticSchwartzOrbitalUniformBoundStatement
import Langlands.BaseChange.EllipticSchwartzOrbitalContinuityReduction

/-! # The uniform bound for elliptic Schwartz orbital integrals from local constancy -/

noncomputable section

open Filter Topology MeasureTheory

namespace Langlands.BaseChange

open JacquetLanglands

universe u

section Integral

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

theorem matrixHeight_inv (y : GeneralLinear n F) :
    matrixHeight F n y⁻¹ = matrixHeight F n y := by
  rw [matrixHeight, matrixHeight, inv_inv, max_comm]

/-- Left multiplication by an element with integral entries and integral inverse entries does not
change the height. -/
theorem matrixHeight_mul_left_of_entryNorm_le_one (k y : GeneralLinear n F)
    (hk : entryNorm F n (k : Matrix (Fin n) (Fin n) F) ≤ 1)
    (hk' : entryNorm F n ((k⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) ≤ 1) :
    matrixHeight F n (k * y) = matrixHeight F n y := by
  rw [← matrixHeight_inv (k * y), mul_inv_rev,
    matrixHeight_mul_of_entryNorm_le_one _ _ hk' (by rwa [inv_inv]), matrixHeight_inv]

/-- A matrix with integral entries has integral minors. -/
theorem minorNorm_le_one_of_entryNorm_le_one {d : ℕ} {A : Matrix (Fin n) (Fin n) F}
    (hA : entryNorm F n A ≤ 1) : minorNorm F n d A ≤ 1 := by
  refine minorNorm_le zero_le_one fun s t => ?_
  rw [Archimedean.CompoundMinorProduct.minor]
  refine (residueNormalizedAbsoluteValue_det_le_pow _ zero_le_one fun i j => ?_).trans
    (one_pow _).le
  exact (le_entryNorm A _ _).trans hA

/-- An element with integral entries and integral inverse entries has a unit determinant. -/
theorem abs_det_eq_one_of_entryNorm_le_one (k : GeneralLinear n F)
    (hk : entryNorm F n (k : Matrix (Fin n) (Fin n) F) ≤ 1)
    (hk' : entryNorm F n ((k⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) ≤ 1) :
    LocalField.residueNormalizedAbsoluteValue F (k : Matrix (Fin n) (Fin n) F).det = 1 := by
  have h1 : LocalField.residueNormalizedAbsoluteValue F (k : Matrix (Fin n) (Fin n) F).det ≤ 1 :=
    (residueNormalizedAbsoluteValue_det_le_pow _ zero_le_one fun i j =>
      (le_entryNorm _ i j).trans hk).trans (one_pow _).le
  have h2 : LocalField.residueNormalizedAbsoluteValue F
      ((k⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F).det ≤ 1 :=
    (residueNormalizedAbsoluteValue_det_le_pow _ zero_le_one fun i j =>
      (le_entryNorm _ i j).trans hk').trans (one_pow _).le
  have hprod : LocalField.residueNormalizedAbsoluteValue F (k : Matrix (Fin n) (Fin n) F).det *
      LocalField.residueNormalizedAbsoluteValue F
        ((k⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F).det = 1 := by
    rw [← AbsoluteValue.map_mul, ← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, Matrix.det_one, AbsoluteValue.map_one]
  have h0 := AbsoluteValue.nonneg (LocalField.residueNormalizedAbsoluteValue F)
    (k : Matrix (Fin n) (Fin n) F).det
  have h3 := mul_le_mul_of_nonneg_left h2 h0
  rw [mul_one] at h3
  linarith

/-- Multiplication on either side by an element with integral entries and integral inverse
entries does not change the minor weight. -/
theorem minorSphericalWeight_mul_of_entryNorm_le_one (k y : GeneralLinear n F)
    (hk : entryNorm F n (k : Matrix (Fin n) (Fin n) F) ≤ 1)
    (hk' : entryNorm F n ((k⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) ≤ 1) :
    minorSphericalWeight F n (k * y) = minorSphericalWeight F n y ∧
      minorSphericalWeight F n (y * k) = minorSphericalWeight F n y := by
  have hdk := abs_det_eq_one_of_entryNorm_le_one k hk hk'
  have hm : ∀ d : ℕ, minorNorm F n d (k : Matrix (Fin n) (Fin n) F) ≤ 1 := fun d =>
    minorNorm_le_one_of_entryNorm_le_one hk
  have hm' : ∀ d : ℕ, minorNorm F n d ((k⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) ≤ 1 :=
    fun d => minorNorm_le_one_of_entryNorm_le_one hk'
  have hleft : ∀ d : ℕ, minorNorm F n d ((k * y : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) =
      minorNorm F n d (y : Matrix (Fin n) (Fin n) F) := by
    intro d
    apply le_antisymm
    · rw [Units.val_mul]
      exact (minorNorm_mul_le d _ _).trans (mul_le_of_le_one_left (minorNorm_nonneg d _) (hm d))
    · have h : (y : Matrix (Fin n) (Fin n) F) =
          ((k⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) *
            ((k * y : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) := by
        rw [← Units.val_mul, inv_mul_cancel_left]
      rw [h]
      exact (minorNorm_mul_le d _ _).trans (mul_le_of_le_one_left (minorNorm_nonneg d _) (hm' d))
  have hright : ∀ d : ℕ,
      minorNorm F n d ((y * k : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) =
        minorNorm F n d (y : Matrix (Fin n) (Fin n) F) := by
    intro d
    apply le_antisymm
    · rw [Units.val_mul]
      exact (minorNorm_mul_le d _ _).trans (mul_le_of_le_one_right (minorNorm_nonneg d _) (hm d))
    · have h : (y : Matrix (Fin n) (Fin n) F) =
          ((y * k : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) *
            ((k⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) := by
        rw [← Units.val_mul, mul_inv_cancel_right]
      rw [h]
      exact (minorNorm_mul_le d _ _).trans
        (mul_le_of_le_one_right (minorNorm_nonneg d _) (hm' d))
  have hdetl : LocalField.residueNormalizedAbsoluteValue F
      ((k * y : GeneralLinear n F) : Matrix (Fin n) (Fin n) F).det =
      LocalField.residueNormalizedAbsoluteValue F (y : Matrix (Fin n) (Fin n) F).det := by
    rw [Units.val_mul, Matrix.det_mul, AbsoluteValue.map_mul, hdk, one_mul]
  have hdetr : LocalField.residueNormalizedAbsoluteValue F
      ((y * k : GeneralLinear n F) : Matrix (Fin n) (Fin n) F).det =
      LocalField.residueNormalizedAbsoluteValue F (y : Matrix (Fin n) (Fin n) F).det := by
    rw [Units.val_mul, Matrix.det_mul, AbsoluteValue.map_mul, hdk, mul_one]
  refine ⟨?_, ?_⟩
  · simp only [minorSphericalWeight, hdetl, hleft]
  · simp only [minorSphericalWeight, hdetr, hright]

/-- If `σ(y) ≤ R`, the entries of `y` and `y⁻¹` are at most `e^R` in absolute value. -/
theorem entries_le_exp_of_matrixHeight_le (hn : 0 < n) {y : GeneralLinear n F} {R : ℝ}
    (hy : matrixHeight F n y ≤ R) (i j : Fin n) :
    LocalField.residueNormalizedAbsoluteValue F ((y : Matrix (Fin n) (Fin n) F) i j) ≤
        Real.exp R ∧
      LocalField.residueNormalizedAbsoluteValue F
        (((y⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) i j) ≤ Real.exp R := by
  have h1 := one_le_max_entryNorm hn y
  have hmax : max (entryNorm F n (y : Matrix (Fin n) (Fin n) F))
      (entryNorm F n ((y⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F)) ≤ Real.exp R := by
    rw [← Real.exp_log (zero_lt_one.trans_le h1)]
    exact Real.exp_le_exp.mpr hy
  exact ⟨(le_entryNorm _ i j).trans ((le_max_left _ _).trans hmax),
    (le_entryNorm _ i j).trans ((le_max_right _ _).trans hmax)⟩

end Integral

/-- The proposition that local constancy of regular elliptic orbital integrals of bi-invariant
test functions and finiteness of the orbital integrals of the Schwartz majorant at points
arbitrarily close to a regular elliptic element imply the uniform bound of
`EllipticSchwartzOrbitalUniformBoundStatement`. -/
def EllipticSchwartzOrbitalUniformBoundReductionStatement.{u'} : Prop :=
  EllipticHeckeOrbitalLocalConstancyStatement.{u'} →
    EllipticSchwartzOrbitalNearbyFinitenessStatement.{u'} →
      EllipticSchwartzOrbitalUniformBoundStatement.{u'}

/-- Proof of `EllipticSchwartzOrbitalUniformBoundReductionStatement`: the truncations of the
majorant to `σ ≤ R` are compactly supported and bi-invariant under a compact open subgroup, so
their orbital integrals are constant near `γ`; monotone convergence passes to the majorant, and
one nearby point of finite integral bounds all of them. -/
theorem ellipticSchwartzOrbitalUniformBoundReduction :
    EllipticSchwartzOrbitalUniformBoundReductionStatement.{u} := by
  intro hD1 hD2 F _ _ _ _ _ n hn G Z μ _ γ hγ
  classical
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let := centralQuotientMeasurableSpace F n
  have := centralQuotientBorelSpace F n
  have hcZ : IsClosed (Z : Set G) := by
    have hset : (Z : Set G) = ⋂ a : G, {b | a * b = b * a} := by
      ext b
      simp [Z, Subgroup.mem_center_iff]
    rw [hset]
    exact isClosed_iInter fun a => isClosed_eq (continuous_const.mul continuous_id)
      (continuous_id.mul continuous_const)
  have : IsClosed (Z : Set G) := hcZ
  obtain ⟨r, hr⟩ := hD2 F n hn μ γ hγ
  obtain ⟨L, hL⟩ := exists_openSubgroup_entryNorm_le_one F n
  obtain ⟨K, hKc, hKL⟩ := LocalFieldTopology.generalLinear_compactOpen F n (L : Set G)
    (L.isOpen.mem_nhds L.one_mem)
  obtain ⟨U, hUo, hγU, hU⟩ := hD1 F n hn μ γ hγ K hKc
  let U' : Set G := U ∩ {g | IsRegularElliptic g}
  have hU'o : IsOpen U' := hUo.inter (isOpen_regularElliptic F n)
  have hγU' : γ ∈ U' := ⟨hγU, hγ⟩
  obtain ⟨x₀, hx₀, hfin⟩ := hr U' hU'o hγU'
  -- the orbit maps
  have hconj_out : ∀ x g : G, Quotient.out (QuotientGroup.mk g : G ⧸ Z) * x *
      (Quotient.out (QuotientGroup.mk g : G ⧸ Z))⁻¹ = g * x * g⁻¹ := by
    intro x g
    obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul Z g
    rw [hz]
    have hc : (z : G) * x = x * z := (Subgroup.mem_center_iff.mp z.2 x).symm
    rw [mul_inv_rev, mul_assoc g (z : G) x, hc]
    simp only [mul_assoc, mul_inv_cancel_left]
  have hdesc : ∀ (φ : G → ℝ) (x : G), Continuous φ →
      Continuous fun q : G ⧸ Z => φ (Quotient.out q * x * (Quotient.out q)⁻¹) := by
    intro φ x hφ
    refine (QuotientGroup.isQuotientMap_mk Z).continuous_iff.mpr ?_
    have heq : (fun q : G ⧸ Z => φ (Quotient.out q * x * (Quotient.out q)⁻¹)) ∘
        QuotientGroup.mk = fun g => φ (g * x * g⁻¹) := funext fun g => by
      simp only [Function.comp_apply, hconj_out]
    rw [heq]
    exact hφ.comp ((continuous_id.mul continuous_const).mul continuous_inv)
  -- the majorant and its truncations
  let Φ : G → ℝ := fun y => minorSphericalWeight F n y * (1 + matrixHeight F n y) ^ (-r)
  have hΦnn : ∀ y, 0 ≤ Φ y := fun y => mul_nonneg (minorSphericalWeight_pos y).le
    (Real.rpow_nonneg (by linarith [matrixHeight_nonneg (F := F) y]) _)
  let ΦR : ℕ → G → ℝ := fun R y => if matrixHeight F n y ≤ R then Φ y else 0
  have hΦRnn : ∀ R y, 0 ≤ ΦR R y := fun R y => by
    simp only [ΦR]
    split_ifs
    · exact hΦnn y
    · exact le_rfl
  have hΦR_le : ∀ R y, ΦR R y ≤ Φ y := fun R y => by
    simp only [ΦR]
    split_ifs
    · exact le_rfl
    · exact hΦnn y
  have hKint : ∀ k ∈ K, entryNorm F n (k : Matrix (Fin n) (Fin n) F) ≤ 1 ∧
      entryNorm F n ((k⁻¹ : G) : Matrix (Fin n) (Fin n) F) ≤ 1 := fun k hk => hL k (hKL hk)
  have hΦR_right : ∀ R g, ∀ k ∈ K, ΦR R (g * k) = ΦR R g := fun R g k hk => by
    simp only [ΦR, Φ, matrixHeight_mul_of_entryNorm_le_one g k (hKint k hk).1 (hKint k hk).2,
      (minorSphericalWeight_mul_of_entryNorm_le_one k g (hKint k hk).1 (hKint k hk).2).2]
  have hΦR_left : ∀ R g, ∀ k ∈ K, ΦR R (k * g) = ΦR R g := fun R g k hk => by
    simp only [ΦR, Φ,
      matrixHeight_mul_left_of_entryNorm_le_one k g (hKint k hk).1 (hKint k hk).2,
      (minorSphericalWeight_mul_of_entryNorm_le_one k g (hKint k hk).1 (hKint k hk).2).1]
  have hΦRc : ∀ R, Continuous (ΦR R) := fun R =>
    Plancherel.LeviInvariantIwasawaExchange.continuous_of_mul_right_invariant K.isOpen (ΦR R)
      (hΦR_right R)
  -- integrability of the truncated orbital functions at regular elliptic points
  have hint : ∀ (R : ℕ) (x : G), IsRegularElliptic x →
      Integrable (fun q : G ⧸ Z => ΦR R (Quotient.out q * x * (Quotient.out q)⁻¹)) μ := by
    intro R x hx
    obtain ⟨Q, hQ, hQprop⟩ := exists_isCompact_conj_entry_le hn (isCompact_singleton (x := x))
      (fun y hy => by rw [Set.mem_singleton_iff.mp hy]; exact hx.2) (Real.exp R)
    refine (hdesc _ x (hΦRc R)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (hQ.image QuotientGroup.continuous_mk) fun q hq => ?_)
    by_contra hne
    apply hq
    have hy : matrixHeight F n (Quotient.out q * x * (Quotient.out q)⁻¹) ≤ R := by
      by_contra hgt
      exact hne (by simp only [ΦR, hgt, ite_false])
    obtain ⟨z, hz, hzQ⟩ := hQprop (Quotient.out q) x rfl
      (entries_le_exp_of_matrixHeight_le hn hy)
    exact ⟨_, hzQ, by rw [QuotientGroup.mk_mul_of_mem _ hz, QuotientGroup.out_eq']⟩
  -- the truncated orbital integrals are constant on `U'`
  have heqR : ∀ (R : ℕ) (x : G), x ∈ U' →
      ∫⁻ q, ENNReal.ofReal (ΦR R (Quotient.out q * x * (Quotient.out q)⁻¹)) ∂μ =
        ∫⁻ q, ENNReal.ofReal (ΦR R (Quotient.out q * γ * (Quotient.out q)⁻¹)) ∂μ := by
    intro R x hx
    let fR : G → ℂ := fun y => (ΦR R y : ℂ)
    have hbi : HarishChandraSchwartz.IsBiInvariant K.toSubgroup fR := by
      intro h₁ h₁m h₂ h₂m g
      simp only [fR, hΦR_right R (h₁ * g) h₂ h₂m, hΦR_left R g h₁ h₁m]
    have hcs : HasCompactSupport fR := by
      refine HasCompactSupport.intro (isCompact_generalLinear_entry_le F n (Real.exp R))
        fun y hy => ?_
      by_contra hne
      apply hy
      have hσ : matrixHeight F n y ≤ R := by
        by_contra hgt
        exact hne (by simp only [fR, ΦR, hgt, ite_false, Complex.ofReal_zero])
      exact fun i j => entries_le_exp_of_matrixHeight_le hn hσ i j
    have hc := hU fR hbi hcs x hx.1
    simp only [fR, integral_complex_ofReal] at hc
    have hreal := Complex.ofReal_injective hc
    rw [← ofReal_integral_eq_lintegral_ofReal (hint R x hx.2)
        (Eventually.of_forall fun q => hΦRnn R _),
      ← ofReal_integral_eq_lintegral_ofReal (hint R γ hγ)
        (Eventually.of_forall fun q => hΦRnn R _), hreal]
  -- monotone convergence
  have hsup : ∀ x : G, ∫⁻ q, ENNReal.ofReal (Φ (Quotient.out q * x * (Quotient.out q)⁻¹)) ∂μ =
      ⨆ R : ℕ, ∫⁻ q, ENNReal.ofReal (ΦR R (Quotient.out q * x * (Quotient.out q)⁻¹)) ∂μ := by
    intro x
    rw [← lintegral_iSup (fun R => (hdesc _ x (hΦRc R)).measurable.ennreal_ofReal)]
    · congr 1
      funext q
      set y := Quotient.out q * x * (Quotient.out q)⁻¹
      refine le_antisymm ?_ (iSup_le fun R => ENNReal.ofReal_le_ofReal (hΦR_le R y))
      obtain ⟨R, hR⟩ := exists_nat_ge (matrixHeight F n y)
      refine le_iSup_of_le R (le_of_eq ?_)
      simp only [ΦR, hR, ite_true]
    · intro R R' hRR' q
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [ΦR]
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (h1.trans (by exact_mod_cast hRR')) h2
      · exact hΦnn _
      · exact le_rfl
  have heq : ∀ x ∈ U', ∫⁻ q, ENNReal.ofReal (Φ (Quotient.out q * x * (Quotient.out q)⁻¹)) ∂μ =
      ∫⁻ q, ENNReal.ofReal (Φ (Quotient.out q * γ * (Quotient.out q)⁻¹)) ∂μ := by
    intro x hx
    rw [hsup x, hsup γ]
    exact iSup_congr fun R => heqR R x hx
  refine ⟨r, U', hU'o, hγU',
    ∫⁻ q, ENNReal.ofReal (Φ (Quotient.out q * γ * (Quotient.out q)⁻¹)) ∂μ, ?_,
    fun x hx => (heq x hx).le⟩
  rw [← heq x₀ hx₀]
  exact hfin

end Langlands.BaseChange
