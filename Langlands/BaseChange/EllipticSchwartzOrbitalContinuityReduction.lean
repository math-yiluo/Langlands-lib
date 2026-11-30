import Langlands.BaseChange.EllipticSchwartzOrbitalContinuityStatement
import Langlands.BaseChange.EllipticSchwartzOrbitalUniformBoundStatement
import Langlands.BaseChange.EllipticConjugationCompactness
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Langlands.Representation.Plancherel.LeviInvariantIwasawaExchange

/-! # Continuity of elliptic Schwartz orbital integrals from a uniform bound -/

noncomputable section

open Filter Topology MeasureTheory

namespace Langlands.BaseChange

open JacquetLanglands

universe u

section Height

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (n : ℕ)

/-- `GL_n(F)` has an open subgroup whose elements and their inverses have entries of absolute
value at most `1`. -/
theorem exists_openSubgroup_entryNorm_le_one :
    ∃ L : OpenSubgroup (GeneralLinear n F), ∀ k ∈ L,
      entryNorm F n (k : Matrix (Fin n) (Fin n) F) ≤ 1 ∧
      entryNorm F n ((k⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) ≤ 1 := by
  have hc := Plancherel.continuous_residueNormalizedAbsoluteValue F
  let W : Set (GeneralLinear n F) := {k | ∀ i j,
    LocalField.residueNormalizedAbsoluteValue F
        ((k : Matrix (Fin n) (Fin n) F) i j - (1 : Matrix (Fin n) (Fin n) F) i j) < 1 ∧
      LocalField.residueNormalizedAbsoluteValue F
        (((k⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) i j -
          (1 : Matrix (Fin n) (Fin n) F) i j) < 1}
  have hWo : IsOpen W := by
    simp only [W, Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => IsOpen.inter
      (isOpen_lt (hc.comp ((Units.continuous_val.matrix_elem i j).sub continuous_const))
        continuous_const)
      (isOpen_lt (hc.comp (((Units.continuous_val.comp continuous_inv).matrix_elem i j).sub
        continuous_const)) continuous_const)
  have h1W : (1 : GeneralLinear n F) ∈ W := fun i j => by simp
  obtain ⟨L, -, hLW⟩ := LocalFieldTopology.generalLinear_compactOpen F n W (hWo.mem_nhds h1W)
  have hint : ∀ a b : F, LocalField.residueNormalizedAbsoluteValue F (a - b) < 1 →
      LocalField.residueNormalizedAbsoluteValue F b ≤ 1 →
      LocalField.residueNormalizedAbsoluteValue F a ≤ 1 := fun a b hab hb => by
    have := LocalField.residueNormalizedAbsoluteValue_add_le_max F (a - b) b
    rw [sub_add_cancel] at this
    exact this.trans (max_le hab.le hb)
  have hone : ∀ i j : Fin n,
      LocalField.residueNormalizedAbsoluteValue F ((1 : Matrix (Fin n) (Fin n) F) i j) ≤ 1 := by
    intro i j
    by_cases h : i = j
    · subst h
      simp
    · simp [Matrix.one_apply_ne h]
  exact ⟨L, fun k hk => ⟨entryNorm_le zero_le_one fun i j => hint _ _ ((hLW hk) i j).1 (hone i j),
    entryNorm_le zero_le_one fun i j => hint _ _ ((hLW hk) i j).2 (hone i j)⟩⟩

variable {F n}

/-- Right multiplication by an element with integral entries and integral inverse entries does
not change the height. -/
theorem matrixHeight_mul_of_entryNorm_le_one (g k : GeneralLinear n F)
    (hk : entryNorm F n (k : Matrix (Fin n) (Fin n) F) ≤ 1)
    (hk' : entryNorm F n ((k⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) ≤ 1) :
    matrixHeight F n (g * k) = matrixHeight F n g := by
  have e1 : entryNorm F n ((g * k : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) =
      entryNorm F n (g : Matrix (Fin n) (Fin n) F) := by
    apply le_antisymm
    · rw [Units.val_mul]
      exact (entryNorm_mul_le _ _).trans (mul_le_of_le_one_right (entryNorm_nonneg _) hk)
    · have h : (g : Matrix (Fin n) (Fin n) F) =
          ((g * k : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) *
            ((k⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) := by
        rw [← Units.val_mul, mul_inv_cancel_right]
      rw [h]
      exact (entryNorm_mul_le _ _).trans (mul_le_of_le_one_right (entryNorm_nonneg _) hk')
  have e2 : entryNorm F n (((g * k)⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) =
      entryNorm F n ((g⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) := by
    apply le_antisymm
    · rw [mul_inv_rev, Units.val_mul]
      exact (entryNorm_mul_le _ _).trans (mul_le_of_le_one_left (entryNorm_nonneg _) hk')
    · have h : ((g⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) =
          (k : Matrix (Fin n) (Fin n) F) *
            (((g * k)⁻¹ : GeneralLinear n F) : Matrix (Fin n) (Fin n) F) := by
        rw [← Units.val_mul, mul_inv_rev, mul_inv_cancel_left]
      rw [h]
      exact (entryNorm_mul_le _ _).trans (mul_le_of_le_one_left (entryNorm_nonneg _) hk)
  rw [matrixHeight, matrixHeight, e1, e2]

end Height

/-- The proposition that the uniform bound of `EllipticSchwartzOrbitalUniformBoundStatement`
implies `EllipticSchwartzOrbitalContinuityStatement`. -/
def EllipticSchwartzOrbitalContinuityReductionStatement.{u'} : Prop :=
  EllipticSchwartzOrbitalUniformBoundStatement.{u'} →
    EllipticSchwartzOrbitalContinuityStatement.{u'}

/-- Proof of `EllipticSchwartzOrbitalContinuityReductionStatement`: integrability and the uniform
bound follow from the Schwartz estimate `|f| ≤ ν_r(f) Ξ (1 + σ)^(-r)`; continuity at `γ` follows
by cutting `f` off at `σ ≤ R`, with the tail bounded uniformly through `ν_(r+1)(f)` and the
compactly supported part handled by dominated convergence on a compact subset of `G / Z`. -/
theorem ellipticSchwartzOrbitalContinuityReduction :
    EllipticSchwartzOrbitalContinuityReductionStatement.{u} := by
  intro hU F _ _ _ _ _ n hn G Z μ _ f hf γ hγ
  classical
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_secondCountableTopology F n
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
  obtain ⟨r, U, hUo, hγU, B, hBtop, hbound⟩ := hU F n hn μ γ hγ
  -- the Schwartz estimates
  have hne : Nonempty (HarishChandraSchwartz.CompactOpenSubgroup G) := by
    obtain ⟨L, hL, -⟩ := LocalFieldTopology.generalLinear_compactOpen F n Set.univ
      Filter.univ_mem
    exact ⟨⟨L, hL⟩⟩
  obtain ⟨K, hKinv, hnu⟩ := (HarishChandraSchwartz.mem_schwartzSubmodule_iff
    (minorSphericalWeight F n) (matrixHeight F n)).mp hf
  have hnorm : ∀ s : ℝ, ∀ y : G, ‖f y‖ ≤
      (HarishChandraSchwartz.nu (minorSphericalWeight F n) (matrixHeight F n) s f).toReal *
        (minorSphericalWeight F n y * (1 + matrixHeight F n y) ^ (-s)) :=
    fun s y => HarishChandraSchwartz.norm_le_of_nu minorSphericalWeight_pos matrixHeight_nonneg
      (hnu s).ne y
  have hfc : Continuous f := Plancherel.LeviInvariantIwasawaExchange.continuous_of_mul_right_invariant K.1.isOpen f fun g k hk => by
    have := hKinv 1 K.1.one_mem k hk g
    rwa [one_mul] at this
  -- the orbital functions
  have hconj_out : ∀ x g : G, Quotient.out (QuotientGroup.mk g : G ⧸ Z) * x *
      (Quotient.out (QuotientGroup.mk g : G ⧸ Z))⁻¹ = g * x * g⁻¹ := by
    intro x g
    obtain ⟨z, hz⟩ := QuotientGroup.mk_out_eq_mul Z g
    rw [hz]
    have hc : (z : G) * x = x * z := (Subgroup.mem_center_iff.mp z.2 x).symm
    rw [mul_inv_rev, mul_assoc g (z : G) x, hc]
    simp only [mul_assoc, mul_inv_cancel_left]
  have hdesc : ∀ (φ : G → ℂ) (x : G), Continuous φ →
      Continuous fun q : G ⧸ Z => φ (Quotient.out q * x * (Quotient.out q)⁻¹) := by
    intro φ x hφ
    refine (QuotientGroup.isQuotientMap_mk Z).continuous_iff.mpr ?_
    have heq : (fun q : G ⧸ Z => φ (Quotient.out q * x * (Quotient.out q)⁻¹)) ∘
        QuotientGroup.mk = fun g => φ (g * x * g⁻¹) := funext fun g => by
      simp only [Function.comp_apply, hconj_out]
    rw [heq]
    exact hφ.comp ((continuous_id.mul continuous_const).mul continuous_inv)
  let o : G → G ⧸ Z → ℂ := fun x q => f (Quotient.out q * x * (Quotient.out q)⁻¹)
  have ho_mk : ∀ x g : G, o x (QuotientGroup.mk g) = f (g * x * g⁻¹) := fun x g => by
    simp only [o, hconj_out]
  have hocont : ∀ x, Continuous (o x) := fun x => hdesc f x hfc
  -- integrability and the uniform bound
  set C₀ := (HarishChandraSchwartz.nu (minorSphericalWeight F n) (matrixHeight F n) r f).toReal
  have hlint : ∀ x ∈ U, ∫⁻ q, ‖o x q‖ₑ ∂μ ≤ ENNReal.ofReal C₀ * B := by
    intro x hx
    calc ∫⁻ q, ‖o x q‖ₑ ∂μ ≤ ∫⁻ q, ENNReal.ofReal C₀ * ENNReal.ofReal
          (minorSphericalWeight F n (Quotient.out q * x * (Quotient.out q)⁻¹) *
            (1 + matrixHeight F n (Quotient.out q * x * (Quotient.out q)⁻¹)) ^ (-r)) ∂μ := by
          refine lintegral_mono fun q => ?_
          rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hnorm r _)
      _ = ENNReal.ofReal C₀ * ∫⁻ q, ENNReal.ofReal
          (minorSphericalWeight F n (Quotient.out q * x * (Quotient.out q)⁻¹) *
            (1 + matrixHeight F n (Quotient.out q * x * (Quotient.out q)⁻¹)) ^ (-r)) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C₀ * B := by gcongr; exact hbound x hx
  have hint : ∀ x ∈ U, Integrable (o x) μ := fun x hx =>
    ⟨(hocont x).aestronglyMeasurable,
      (hlint x hx).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hBtop.lt_top)⟩
  have hnormint : ∀ x ∈ U, ∫ q, ‖o x q‖ ∂μ ≤ (ENNReal.ofReal C₀ * B).toReal := by
    intro x hx
    rw [integral_norm_eq_lintegral_enorm (hocont x).aestronglyMeasurable]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBtop) (hlint x hx)
  refine ⟨o, ho_mk, U, hUo, hγU, (ENNReal.ofReal C₀ * B).toReal,
    fun x hx => ⟨hint x hx, hnormint x hx⟩, ?_⟩
  -- continuity at `γ`
  rw [Metric.tendsto_nhds]
  intro ε hε
  set C₁ := (HarishChandraSchwartz.nu (minorSphericalWeight F n) (matrixHeight F n) (r + 1)
    f).toReal
  have hC₁ : 0 ≤ C₁ := ENNReal.toReal_nonneg
  -- the cutoff level
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ C₁ / (1 + R) * B.toReal < ε / 3 := by
    refine ⟨3 * (C₁ * B.toReal) / ε, by positivity, ?_⟩
    have hpos : 0 < 1 + 3 * (C₁ * B.toReal) / ε := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpos]
    have h3 : ε / 3 * (1 + 3 * (C₁ * B.toReal) / ε) = ε / 3 + C₁ * B.toReal := by
      field_simp
    rw [h3]
    linarith
  -- the truncated function
  obtain ⟨L, hL⟩ := exists_openSubgroup_entryNorm_le_one F n
  let h : G → ℂ := fun y => if matrixHeight F n y ≤ R then f y else 0
  have hhc : Continuous h := Plancherel.LeviInvariantIwasawaExchange.continuous_of_mul_right_invariant (K.1 ⊓ L).isOpen h fun g k hk => by
    have hf' : f (g * k) = f g := by
      have := hKinv 1 K.1.one_mem k hk.1 g
      rwa [one_mul] at this
    have hσ' := matrixHeight_mul_of_entryNorm_le_one g k (hL k hk.2).1 (hL k hk.2).2
    simp only [h, hf', hσ']
  let oR : G → G ⧸ Z → ℂ := fun x q => h (Quotient.out q * x * (Quotient.out q)⁻¹)
  have hoRcont : ∀ x, Continuous (oR x) := fun x => hdesc h x hhc
  have hoRle : ∀ x q, ‖oR x q‖ ≤ ‖o x q‖ := by
    intro x q
    simp only [oR, o, h]
    split_ifs
    · exact le_rfl
    · simp
  have hintR : ∀ x ∈ U, Integrable (oR x) μ := fun x hx =>
    (hint x hx).mono (hoRcont x).aestronglyMeasurable (Eventually.of_forall (hoRle x))
  -- the tail is uniformly small
  have htail : ∀ x ∈ U, ‖∫ q, (o x q - oR x q) ∂μ‖ ≤ C₁ / (1 + R) * B.toReal := by
    intro x hx
    have hpt : ∀ q, ENNReal.ofReal ‖o x q - oR x q‖ ≤ ENNReal.ofReal (C₁ / (1 + R)) *
        ENNReal.ofReal
          (minorSphericalWeight F n (Quotient.out q * x * (Quotient.out q)⁻¹) *
            (1 + matrixHeight F n (Quotient.out q * x * (Quotient.out q)⁻¹)) ^ (-r)) := by
      intro q
      set y := Quotient.out q * x * (Quotient.out q)⁻¹
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      by_cases hy : matrixHeight F n y ≤ R
      · have : o x q - oR x q = 0 := by simp only [o, oR, h, y, hy, ite_true, sub_self]
        rw [this, norm_zero]
        exact mul_nonneg (by positivity)
          (mul_nonneg (minorSphericalWeight_pos y).le
            (Real.rpow_nonneg (by linarith [matrixHeight_nonneg (F := F) y]) _))
      · have : o x q - oR x q = f y := by simp only [o, oR, h, y, hy, ite_false, sub_zero]
        rw [this]
        have hσ := matrixHeight_nonneg (F := F) y
        have hb : 0 < 1 + matrixHeight F n y := by linarith
        have hRy : 1 + R ≤ 1 + matrixHeight F n y := by linarith [not_le.mp hy]
        refine (hnorm (r + 1) y).trans ?_
        have hsplit : (1 + matrixHeight F n y) ^ (-(r + 1)) =
            (1 + matrixHeight F n y) ^ (-r) * (1 + matrixHeight F n y)⁻¹ := by
          rw [show -(r + 1) = -r + -1 by ring, Real.rpow_add hb, Real.rpow_neg_one]
        rw [hsplit]
        have hinv : (1 + matrixHeight F n y)⁻¹ ≤ (1 + R)⁻¹ := inv_anti₀ (by linarith) hRy
        have hw : 0 ≤ minorSphericalWeight F n y * (1 + matrixHeight F n y) ^ (-r) :=
          mul_nonneg (minorSphericalWeight_pos y).le (Real.rpow_nonneg hb.le _)
        calc C₁ * (minorSphericalWeight F n y *
              ((1 + matrixHeight F n y) ^ (-r) * (1 + matrixHeight F n y)⁻¹))
            = C₁ * (minorSphericalWeight F n y * (1 + matrixHeight F n y) ^ (-r)) *
                (1 + matrixHeight F n y)⁻¹ := by ring
          _ ≤ C₁ * (minorSphericalWeight F n y * (1 + matrixHeight F n y) ^ (-r)) *
                (1 + R)⁻¹ := mul_le_mul_of_nonneg_left hinv (mul_nonneg hC₁ hw)
          _ = C₁ / (1 + R) * (minorSphericalWeight F n y *
                (1 + matrixHeight F n y) ^ (-r)) := by ring
    have hl : ∫⁻ q, ENNReal.ofReal ‖o x q - oR x q‖ ∂μ ≤ ENNReal.ofReal (C₁ / (1 + R)) * B := by
      calc ∫⁻ q, ENNReal.ofReal ‖o x q - oR x q‖ ∂μ
          ≤ ∫⁻ q, ENNReal.ofReal (C₁ / (1 + R)) * ENNReal.ofReal
            (minorSphericalWeight F n (Quotient.out q * x * (Quotient.out q)⁻¹) *
              (1 + matrixHeight F n (Quotient.out q * x * (Quotient.out q)⁻¹)) ^ (-r)) ∂μ :=
            lintegral_mono hpt
        _ = ENNReal.ofReal (C₁ / (1 + R)) * ∫⁻ q, ENNReal.ofReal
            (minorSphericalWeight F n (Quotient.out q * x * (Quotient.out q)⁻¹) *
              (1 + matrixHeight F n (Quotient.out q * x * (Quotient.out q)⁻¹)) ^ (-r)) ∂μ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (C₁ / (1 + R)) * B := by gcongr; exact hbound x hx
    refine (norm_integral_le_lintegral_norm _).trans ?_
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBtop) hl).trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  -- the truncated part converges by dominated convergence
  have hmain : Tendsto (fun x => ∫ q, oR x q ∂μ) (𝓝 γ) (𝓝 (∫ q, oR γ q ∂μ)) := by
    obtain ⟨Cc, hCc, hγC, hCsub⟩ :=
      exists_compact_subset (hUo.inter (isOpen_regularElliptic F n)) ⟨hγU, hγ⟩
    obtain ⟨Q, hQ, hQprop⟩ := exists_isCompact_conj_entry_le hn hCc
      (fun x hx => (hCsub hx).2.2) (Real.exp R)
    obtain ⟨Mf, hMf⟩ := (isCompact_generalLinear_entry_le F n (Real.exp R)).exists_bound_of_continuousOn
      hfc.continuousOn
    have hentries : ∀ y : G, matrixHeight F n y ≤ R → ∀ i j,
        LocalField.residueNormalizedAbsoluteValue F ((y : Matrix (Fin n) (Fin n) F) i j) ≤
            Real.exp R ∧
          LocalField.residueNormalizedAbsoluteValue F
            (((y⁻¹ : G) : Matrix (Fin n) (Fin n) F) i j) ≤ Real.exp R := by
      intro y hy i j
      have h1 := one_le_max_entryNorm hn y
      have hmax : max (entryNorm F n (y : Matrix (Fin n) (Fin n) F))
          (entryNorm F n ((y⁻¹ : G) : Matrix (Fin n) (Fin n) F)) ≤ Real.exp R := by
        rw [← Real.exp_log (zero_lt_one.trans_le h1)]
        exact Real.exp_le_exp.mpr hy
      exact ⟨(le_entryNorm _ i j).trans ((le_max_left _ _).trans hmax),
        (le_entryNorm _ i j).trans ((le_max_right _ _).trans hmax)⟩
    let S : Set (G ⧸ Z) := (QuotientGroup.mk : G → G ⧸ Z) '' Q
    have hS : IsCompact S := hQ.image QuotientGroup.continuous_mk
    have hSm : MeasurableSet S := hS.isClosed.measurableSet
    refine tendsto_integral_filter_of_dominated_convergence (S.indicator fun _ => max Mf 0)
      (Eventually.of_forall fun x => (hoRcont x).aestronglyMeasurable) ?_ ?_ ?_
    · refine Filter.eventually_of_mem (mem_interior_iff_mem_nhds.mp hγC) fun x hx => ?_
      refine Eventually.of_forall fun q => ?_
      set y := Quotient.out q * x * (Quotient.out q)⁻¹
      by_cases hy : matrixHeight F n y ≤ R
      · obtain ⟨z, hz, hzQ⟩ := hQprop (Quotient.out q) x hx (hentries y hy)
        have hqS : q ∈ S := ⟨_, hzQ, by rw [QuotientGroup.mk_mul_of_mem _ hz,
          QuotientGroup.out_eq']⟩
        rw [Set.indicator_of_mem hqS]
        have : oR x q = f y := by simp only [oR, h, y, hy, ite_true]
        rw [this]
        exact (hMf y (hentries y hy)).trans (le_max_left _ _)
      · have : oR x q = 0 := by simp only [oR, h, y, hy, ite_false]
        rw [this, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => le_max_right _ _) q
    · rw [integrable_indicator_iff hSm]
      exact integrableOn_const hS.measure_lt_top.ne
    · refine Eventually.of_forall fun q => ?_
      exact ((hhc.comp ((continuous_const.mul continuous_id).mul continuous_const)).tendsto γ)
  -- conclusion
  have hev := (Metric.tendsto_nhds.mp hmain) (ε / 3) (by positivity)
  filter_upwards [hev, hUo.mem_nhds hγU] with x hx hxU
  have e1 : ∫ q, o x q ∂μ = ∫ q, oR x q ∂μ + ∫ q, (o x q - oR x q) ∂μ := by
    rw [integral_sub (hint x hxU) (hintR x hxU)]
    ring
  have e2 : ∫ q, o γ q ∂μ = ∫ q, oR γ q ∂μ + ∫ q, (o γ q - oR γ q) ∂μ := by
    rw [integral_sub (hint γ hγU) (hintR γ hγU)]
    ring
  have t1 := htail x hxU
  have t2 := htail γ hγU
  rw [dist_eq_norm] at hx ⊢
  rw [e1, e2]
  calc ‖∫ q, oR x q ∂μ + ∫ q, (o x q - oR x q) ∂μ -
        (∫ q, oR γ q ∂μ + ∫ q, (o γ q - oR γ q) ∂μ)‖
      = ‖(∫ q, oR x q ∂μ - ∫ q, oR γ q ∂μ) + ∫ q, (o x q - oR x q) ∂μ -
          ∫ q, (o γ q - oR γ q) ∂μ‖ := by ring_nf
    _ ≤ ‖∫ q, oR x q ∂μ - ∫ q, oR γ q ∂μ‖ + ‖∫ q, (o x q - oR x q) ∂μ‖ +
          ‖∫ q, (o γ q - oR γ q) ∂μ‖ := norm_sub_le_of_le (norm_add_le _ _) le_rfl
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

end Langlands.BaseChange
