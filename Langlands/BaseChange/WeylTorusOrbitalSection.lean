import Langlands.Analysis.Local.QuotientNormalizingFunction
import Langlands.BaseChange.EllipticWeylIntegration
import Langlands.BaseChange.OrdinaryWeylOrbit
import Langlands.BaseChange.WeylTorusConjugatorHeight

/-!
# Torus orbital integrals bounded by integrals over `GL_n(F)`

`IsCompatible.measure_mul_lintegral_le_setLIntegral` is a section estimate for Weil's formula:
if every coset `H g` contains a point `s g` with `V s g ⊆ A`, then `μH(V)` times the integral of
a function on `H \ G` is at most the integral of its pullback over `A`.

`WeylTorus.exists_orbital_le_conjugation_lintegral` applies it to a rational maximal torus `T`
of `GL_n(F)`, with `A` the set of `y` whose height is controlled by the height of `y⁻¹ t y` and
`|log |D(t)||` (`WeylTorus.exists_conjugator_matrixHeight_le`). The orbital integral over
`T \ GL_n(F)` of `f(y⁻¹ t y) (1 + σ(y⁻¹ t y))^(-r)` is then bounded by a constant times
`((1 + A)(1 + |log |D(t)||))^r` times `∫ f(y⁻¹ t y) (1 + σ(y))^(-r) dy` over the whole group.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Langlands.QuotientIntegration

universe u

section Section

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {H : Subgroup G} [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
  {μG : Measure G} [IsFiniteMeasureOnCompacts μG]
  {μH : Measure H} [μH.IsMulRightInvariant] [IsFiniteMeasureOnCompacts μH]
  {ν : Measure (LeftQuotient H)}

/-- **Section estimate.** If every coset `H g` contains a point `s g` with `V s g ⊆ A`, then
`μH(V) ∫_{H\G} φ dν ≤ ∫_A φ(H g) dμG(g)`. -/
theorem IsCompatible.measure_mul_lintegral_le_setLIntegral
    (hH : IsClosed (H : Set G)) (hν : IsCompatible H μG μH ν)
    (φ : LeftQuotient H → ℝ≥0∞) (hφ : Measurable fun g => φ (leftQuotientMap H g))
    {A : Set G} (hA : MeasurableSet A) (V : Set H)
    (hsec : ∀ g, ∃ s : H, ∀ v ∈ V, ((v * s : H) : G) * g ∈ A) :
    μH V * ∫⁻ q, φ q ∂ν ≤ ∫⁻ g in A, φ (leftQuotientMap H g) ∂μG := by
  rw [← lintegral_indicator hA,
    hν.lintegral_eq_lintegral_quotientAverageENNReal hH _ (hφ.indicator hA)]
  refine (lintegral_const_mul_le _ _).trans (lintegral_mono fun q => ?_)
  induction q using Quotient.inductionOn with
  | h g =>
    obtain ⟨s, hs⟩ := hsec g
    rw [quotientAverageENNReal_mk]
    set c := φ (Quotient.mk _ g)
    have hmeas : Measurable fun h : H =>
        A.indicator (fun g => φ (leftQuotientMap H g)) (h.val * g) :=
      (hφ.indicator hA).comp (continuous_subtype_val.mul continuous_const).measurable
    have hsub : (fun h : H => h * s⁻¹) ⁻¹' V ⊆
        {h : H | c ≤ A.indicator (fun g => φ (leftQuotientMap H g)) (h.val * g)} := by
      intro h hh
      have hmem := hs _ hh
      simp only [inv_mul_cancel_right] at hmem
      simp only [Set.mem_ofPred_eq, Set.indicator_of_mem hmem]
      apply le_of_eq
      change φ (Quotient.mk _ g) = φ (Quotient.mk _ (h.val * g))
      congr 1
      apply Quotient.sound
      exact QuotientGroup.rightRel_apply.mpr (by simp)
    calc μH V * c = c * μH ((fun h : H => h * s⁻¹) ⁻¹' V) := by
          rw [measure_preimage_mul_right, mul_comm]
      _ ≤ c * μH {h : H | c ≤ A.indicator (fun g => φ (leftQuotientMap H g)) (h.val * g)} :=
          mul_le_mul_right (measure_mono hsub) _
      _ ≤ _ := mul_meas_ge_le_lintegral hmeas c

end Section

end Langlands.QuotientIntegration

namespace Langlands.BaseChange

open QuotientIntegration JacquetLanglands

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

/-- In positive rank, the logarithmic matrix height is continuous. -/
theorem continuous_matrixHeight_of_pos (hn : 0 < n) : Continuous (matrixHeight F n) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let := (LocalField.residueNormalizedAbsoluteValue F).toNormedField
  have h : Continuous (fun g : GeneralLinear n F => BaseChange.entryNorm F n g.val) := by
    have heq (g : GeneralLinear n F) :
        BaseChange.entryNorm F n g.val = HarishChandraSchwartz.entryNorm g.val :=
      le_antisymm (BaseChange.entryNorm_le (HarishChandraSchwartz.entryNorm_nonneg _) fun i j =>
        HarishChandraSchwartz.norm_le_entryNorm g.val i j)
        (HarishChandraSchwartz.entryNorm_le fun i j => le_entryNorm g.val i j)
    simp_rw [heq]
    exact HarishChandraSchwartz.continuous_entryNorm_comp fun i j =>
      (Plancherel.continuous_residueNormalizedAbsoluteValue F).comp
        (Units.continuous_val.matrix_elem i j)
  exact (h.max (h.comp continuous_inv)).log fun g =>
    (zero_lt_one.trans_le (one_le_max_entryNorm hn g)).ne'

/-- If `1 + a ≤ M (1 + b)` with `M ≥ 0`, then `(1 + b)^(-r) ≤ M^r (1 + a)^(-r)`. -/
theorem one_add_rpow_neg_le_of_le_mul {a b M r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r)
    (h : 1 + a ≤ M * (1 + b)) : (1 + b) ^ (-r) ≤ M ^ r * (1 + a) ^ (-r) := by
  have ha' : 0 < 1 + a := by positivity
  have hb' : 0 < 1 + b := by positivity
  have hM : 0 < M := pos_of_mul_pos_left (ha'.trans_le h) hb'.le
  have h' : (1 + a) / M ≤ 1 + b := (div_le_iff₀' hM).mpr h
  have hp := Real.rpow_le_rpow_of_nonpos (div_pos ha' hM) h' (neg_nonpos.mpr hr)
  rwa [Real.div_rpow ha'.le hM.le, Real.rpow_neg hM.le, div_eq_mul_inv, inv_inv,
    mul_comm] at hp

/-- **Orbital integrals bounded by conjugation integrals.** For a rational maximal torus `T` of
`GL_n(F)` there are constants `c < ∞` and `A ≥ 0` such that for every regular `t ∈ T`, every
`r ≥ 0` and every measurable `f ≥ 0`, the orbital integral of `f (1 + σ)^(-r)` at `t` is at most
`c ((1 + A)(1 + |log |D(t)||))^r ∫ f(y⁻¹ t y) (1 + σ(y))^(-r) dy`. -/
theorem WeylTorus.exists_orbital_le_conjugation_lintegral (hn : 0 < n) (T : WeylTorus F n)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    (μG : Measure (GeneralLinear n F)) [μG.IsHaarMeasure]
    (μT : Measure T.val) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
    (ν : Measure (LeftQuotient T.val)) (hν : IsCompatible T.val μG μT ν) :
    ∃ (c : ℝ≥0∞) (A : ℝ), c ≠ ⊤ ∧ 0 ≤ A ∧ ∀ (t : T.regularPoints) (r : ℝ), 0 ≤ r →
      ∀ f : GeneralLinear n F → ℝ, Measurable f → (∀ y, 0 ≤ f y) →
      ∫⁻ q, ENNReal.ofReal (f (T.ordinaryOrbitMap (q, t)) *
          (1 + matrixHeight F n (T.ordinaryOrbitMap (q, t))) ^ (-r)) ∂ν ≤
        c * ENNReal.ofReal (((1 + A) * (1 + |Real.log (T.discriminantWeight t : ℝ)|)) ^ r) *
          ∫⁻ y, ENNReal.ofReal (f (y⁻¹ * t.val.val * y) *
            (1 + matrixHeight F n y) ^ (-r)) ∂μG := by
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_secondCountableTopology F n
  have hclosed := T.isClosed_subgroup
  have : LocallyCompactSpace T.val := hclosed.locallyCompactSpace
  have hσc := continuous_matrixHeight_of_pos (F := F) hn
  obtain ⟨CA, hCA, hconj⟩ := WeylTorus.exists_conjugator_matrixHeight_le F n T
  -- a compact neighbourhood of `1` in the torus and a bound for the height on it
  obtain ⟨L, hLc, hL1⟩ := exists_compact_mem_nhds (1 : T.val)
  obtain ⟨B, hB⟩ := (hLc.image (hσc.comp continuous_subtype_val)).bddAbove
  have hB' : ∀ v ∈ L, matrixHeight F n (v : GeneralLinear n F) ≤ B := fun v hv =>
    hB ⟨v, hv, rfl⟩
  have hB0 : 0 ≤ B := (matrixHeight_nonneg _).trans (hB' 1 (mem_of_mem_nhds hL1))
  let V : Set T.val := interior L
  have hV0 : μT V ≠ 0 :=
    (isOpen_interior.measure_pos μT ⟨1, mem_interior_iff_mem_nhds.mpr hL1⟩).ne'
  have hVtop : μT V ≠ ⊤ := ((measure_mono interior_subset).trans_lt hLc.measure_lt_top).ne
  refine ⟨(μT V)⁻¹, B + CA, ENNReal.inv_ne_top.mpr hV0, by positivity,
    fun t r hr f hf hf0 => ?_⟩
  set Λ := |Real.log (T.discriminantWeight t : ℝ)| with hΛ
  have hΛ0 : 0 ≤ Λ := abs_nonneg _
  have hcomm : ∀ x ∈ T.val, Commute x t.val.val := by
    intro x hx
    rw [← T.glCentralizer_eq_of_regularPoint t, glCentralizer_eq_centralizer,
      Subgroup.mem_centralizer_singleton_iff] at hx
    exact hx
  have horbit : ∀ (s : T.val) (y : GeneralLinear n F),
      ((s : GeneralLinear n F) * y)⁻¹ * t.val.val * ((s : GeneralLinear n F) * y) =
        y⁻¹ * t.val.val * y := by
    intro s y
    have hs := (hcomm s s.property).eq
    calc ((s : GeneralLinear n F) * y)⁻¹ * t.val.val * ((s : GeneralLinear n F) * y)
        = y⁻¹ * ((s : GeneralLinear n F)⁻¹ * (t.val.val * (s : GeneralLinear n F))) * y := by
          group
      _ = y⁻¹ * ((s : GeneralLinear n F)⁻¹ * ((s : GeneralLinear n F) * t.val.val)) * y := by
          rw [← hs]
      _ = y⁻¹ * t.val.val * y := by group
  let A : Set (GeneralLinear n F) := {y | matrixHeight F n y ≤
    B + CA * (1 + matrixHeight F n (y⁻¹ * t.val.val * y) + Λ)}
  have hAc : IsClosed A := isClosed_le hσc
    (continuous_const.add (continuous_const.mul ((continuous_const.add (hσc.comp
      ((continuous_inv.mul continuous_const).mul continuous_id))).add continuous_const)))
  let φ : LeftQuotient T.val → ℝ≥0∞ := fun q => ENNReal.ofReal (f (T.ordinaryOrbitMap (q, t)) *
    (1 + matrixHeight F n (T.ordinaryOrbitMap (q, t))) ^ (-r))
  have hpos : ∀ y : GeneralLinear n F, 0 < 1 + matrixHeight F n y := fun y => by
    have := matrixHeight_nonneg (F := F) y
    positivity
  have hφ : Measurable fun g => φ (leftQuotientMap T.val g) := by
    have hc : Continuous fun g : GeneralLinear n F => g⁻¹ * t.val.val * g :=
      (continuous_inv.mul continuous_const).mul continuous_id
    refine ENNReal.measurable_ofReal.comp ((hf.comp hc.measurable).mul ?_)
    exact ((continuous_const.add (hσc.comp hc)).rpow_const fun g =>
      Or.inl (hpos _).ne').measurable
  have hsec : ∀ g, ∃ s : T.val, ∀ v ∈ V, ((v * s : T.val) : GeneralLinear n F) * g ∈ A := by
    intro g
    obtain ⟨s, hs⟩ := hconj t g
    refine ⟨s, fun v hv => ?_⟩
    change matrixHeight F n _ ≤ _
    rw [Subgroup.coe_mul, mul_assoc, horbit v, horbit s]
    calc matrixHeight F n ((v : GeneralLinear n F) * ((s : GeneralLinear n F) * g))
        ≤ matrixHeight F n (v : GeneralLinear n F) +
            matrixHeight F n ((s : GeneralLinear n F) * g) := matrixHeight_mul_le _ _
      _ ≤ B + CA * (1 + matrixHeight F n (g⁻¹ * t.val.val * g) + Λ) :=
          add_le_add (hB' v (interior_subset hv)) hs
  have hmain := hν.measure_mul_lintegral_le_setLIntegral hclosed φ hφ hAc.measurableSet V hsec
  rw [ENNReal.mul_le_iff_le_inv hV0 hVtop] at hmain
  refine hmain.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_right ?_ _
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (setLIntegral_le_lintegral A _).trans' (setLIntegral_mono' hAc.measurableSet ?_)
  intro y hy
  change ENNReal.ofReal (f (T.ordinaryOrbitMap (leftQuotientMap T.val y, t)) * _) ≤ _
  rw [ordinaryOrbitMap_mk, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hy' : matrixHeight F n y ≤ B + CA * (1 + matrixHeight F n (y⁻¹ * t.val.val * y) + Λ) := hy
  set σ' := matrixHeight F n (y⁻¹ * t.val.val * y)
  have hσ'0 : 0 ≤ σ' := matrixHeight_nonneg _
  have hle : 1 + matrixHeight F n y ≤ ((1 + (B + CA)) * (1 + Λ)) * (1 + σ') := by
    nlinarith [mul_nonneg hB0 hσ'0, mul_nonneg hB0 hΛ0, mul_nonneg hCA (mul_nonneg hσ'0 hΛ0),
      mul_nonneg hB0 (mul_nonneg hσ'0 hΛ0), mul_nonneg hCA hσ'0, mul_nonneg hCA hΛ0]
  have key := one_add_rpow_neg_le_of_le_mul (matrixHeight_nonneg _) hσ'0 hr hle
  calc f (y⁻¹ * t.val.val * y) * (1 + σ') ^ (-r)
      ≤ f (y⁻¹ * t.val.val * y) * (((1 + (B + CA)) * (1 + Λ)) ^ r *
          (1 + matrixHeight F n y) ^ (-r)) := mul_le_mul_of_nonneg_left key (hf0 _)
    _ = _ := by ring

end Langlands.BaseChange
