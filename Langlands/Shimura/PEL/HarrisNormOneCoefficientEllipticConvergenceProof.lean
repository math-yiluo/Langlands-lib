import Langlands.Shimura.PEL.HarrisNormOneDiscreteSeriesCoefficientReduction
import Langlands.Shimura.PEL.HarrisNormOneCoefficientPositiveDecay
import Langlands.Shimura.PEL.HarrisNormOneBallProfile
import Langlands.Shimura.PEL.HarrisRegularEllipticFormBound
import Langlands.Shimura.PEL.HarrisRegularEllipticOpen
import Langlands.Shimura.Unitary.HarrisBallEllipticMajorant

/-! # Absolute convergence on the regular elliptic locus -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Set
open Langlands.QuotientIntegration
open scoped Classical InnerProductSpace Topology

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "G₊" => normOneUnitary σ
local notation "V" => {y : G₁ | IsRegularSemisimple D C y.val ∧ IsElliptic D C y.val}

section SuccessorRank

variable {r : ℕ}
  (D' : CentralSimpleUnitaryData E F A (r + 1))
  (C' : HarrisSignatureCharts D'.toSecondKindInvolution (r + 1) Φ)

local notation "G₁'" => ↥(normOne D'.rationalInvolution)
local notation "G₊'" => normOneUnitary D'.rationalInvolution
local notation "V'" => {y : G₁' | IsRegularSemisimple D' C' y.val ∧ IsElliptic D' C' y.val}
local notation "last" => Fin.last r
local notation "entry" =>
  (fun g : G₁' => ‖pointMatrices D' C' g.val C'.distinguished last last‖)

private theorem integrable_harrisWeight_on_multiplier_one (μ : Measure G₁') [μ.IsHaarMeasure]
    (hr : 0 < r) :
    Integrable (fun g : G₊' => harrisBallEllipticWeight r (entry g.val))
      (μ.comap G₊'.subtype) := by
  let U := ↥(HarrisUnitaryGroup (r + 1) (E →+* ℝ) C'.distinguished)
  let e := harrisNormOneUnitaryEquiv D' C'
  let μU := μ.comap G₊'.subtype
  let : Module.Finite ℚ A := D'.finite_rat
  let : SecondCountableTopology G₁' := secondCountableTopology_normOne _
  let : SecondCountableTopology G₊' := TopologicalSpace.Subtype.secondCountableTopology _
  let : SecondCountableTopology U := e.symm.toHomeomorph.secondCountableTopology
  let : MeasurableSpace U := borel U
  let : BorelSpace U := ⟨rfl⟩
  let : MeasurableMul₂ U := ⟨continuous_mul.measurable⟩
  let : MeasurableInv U := ⟨continuous_inv.measurable⟩
  let : LocallyCompactSpace U := locallyCompactSpace_harrisUnitaryGroup
  let ν := μU.map e
  let : μ.IsMulRightInvariant := isMulRightInvariant_normOne D' C' μ
  let : μU.IsMulRightInvariant := Measure.IsMulRightInvariant.comap μ
    (f := G₊'.subtype) (isOpen_normOneUnitary _).isOpenEmbedding_subtypeVal.measurableEmbedding
  let : μU.IsHaarMeasure := isHaarMeasure_comap_normOneUnitary _ μ
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  let : ν.IsHaarMeasure := e.isHaarMeasure_map μU
  let : ν.IsMulRightInvariant := isMulRightInvariant_map e μU
  let : ν.IsInvInvariant := Langlands.isInvInvariant_of_isMulRightInvariant ν
  let M := harrisUnitaryComponent (n := r + 1) (d := C'.distinguished) C'.distinguished
  have hM (g : G₊') : M (e g) = pointMatrices D' C' g.val.val C'.distinguished :=
    congrArg (fun z => z.val.1.val C'.distinguished)
      (unitaryInclusion_harrisNormOneUnitaryEquiv D' C' g)
  have hJ (g : U) : star (M g) * signatureMatrix (r + 1) r * M g =
      signatureMatrix (r + 1) r := by
    obtain ⟨g, rfl⟩ := e.surjective g
    rw [hM]
    change (pointMatrices D' C' g.val.val C'.distinguished).conjTranspose *
      signatureMatrix (r + 1) r * pointMatrices D' C' g.val.val C'.distinguished = _
    have hg : multiplier D'.rationalInvolution g.val.val = 1 := g.property
    simpa [hg] using conjTranspose_pointMatrices_distinguished D' C' g.val.val
  have hi := integrable_harrisBallEllipticWeight_last (μ := ν) hr hJ
  have hi' := (he.integrable_map_iff (μ := μU)).mp hi
  refine hi'.congr (Filter.Eventually.of_forall fun g => ?_)
  change harrisBallEllipticWeight r ‖M (e g) last last‖ = _
  rw [hM]

private theorem harris_decay_le_radial_weight {c H B : ℝ}
    (hc : 1 ≤ c) (hH : 1 ≤ H) (hB : 1 ≤ B) (hBH : c ^ 4 ≤ B * H) :
    H ^ (-((r : ℝ) / 2)) * (1 + Real.log H) ^ (-(2 : ℝ)) ≤
      B ^ ((r : ℝ) / 2) * (1 + Real.log B) ^ 2 * harrisBallEllipticWeight r c := by
  have hc' : 0 < c := zero_lt_one.trans_le hc
  have hH' : 0 < H := zero_lt_one.trans_le hH
  have hB' : 0 < B := zero_lt_one.trans_le hB
  have hlc := Real.log_nonneg hc
  have hlH := Real.log_nonneg hH
  have hlB := Real.log_nonneg hB
  have hpow : c ^ (2 * r) ≤ B ^ ((r : ℝ) / 2) * H ^ ((r : ℝ) / 2) := calc
    _ = (c ^ (4 : ℕ)) ^ ((r : ℝ) / 2) := by
      rw [← Real.rpow_natCast c (2 * r), ← Real.rpow_natCast c 4, ← Real.rpow_mul hc'.le]
      push_cast
      ring_nf
    _ ≤ (B * H) ^ ((r : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hBH (by positivity)
    _ = _ := Real.mul_rpow hB'.le hH'.le
  have hlog := Real.log_le_log (by positivity : 0 < c ^ 4) hBH
  rw [Real.log_pow, Real.log_mul hB'.ne' hH'.ne'] at hlog
  norm_num at hlog
  have hl : 1 + Real.log c ≤ (1 + Real.log B) * (1 + Real.log H) := by
    nlinarith [mul_nonneg hlB hlH]
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + Real.log c) hl 2
  rw [mul_pow] at hsq
  have hcross := mul_le_mul hpow hsq (sq_nonneg _) (by positivity)
  have hlogH : 0 < 1 + Real.log H := by linarith
  have hlogc : 0 < 1 + Real.log c := by linarith
  rw [Real.rpow_neg hH'.le, Real.rpow_neg hlogH.le, Real.rpow_two,
    ← _root_.mul_inv_rev, mul_comm ((1 + Real.log H) ^ 2),
    harrisBallEllipticWeight, max_eq_right hc, ← one_div, ← div_eq_mul_inv]
  exact (div_le_div_iff₀ (by positivity) (by positivity)).2 (by
    simpa only [one_mul, mul_assoc, mul_comm, mul_left_comm] using hcross)

private theorem exists_coefficient_bound_on_multiplier_one
    (b : G₁' → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hdec : ∀ g : G₁', g ∈ G₊' → 1 ≤ entry g ^ 2 → ‖b g⁻¹‖ ≤
      M * ((entry g ^ 2) ^ (-((r : ℝ) / 2)) * (1 + Real.log (entry g ^ 2)) ^ (-(2 : ℝ))))
    {K : Set G₁'} (hK : IsCompact K) (hKV : K ⊆ V') :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (x : G₊') (y : G₁'), y ∈ K →
      ‖b (x.val⁻¹ * y⁻¹ * x.val)‖ ≤ L * harrisBallEllipticWeight r (entry x.val) := by
  obtain ⟨ε, hε, hbound⟩ := exists_mul_sq_norm_distinguished_last_le_of_isCompact D' C' hK hKV
  let B := max 1 (ε ^ 2)⁻¹
  have hB : 1 ≤ B := le_max_left _ _
  let L := M * (B ^ ((r : ℝ) / 2) * (1 + Real.log B) ^ 2)
  refine ⟨L, by positivity, fun x y hy => ?_⟩
  let z : G₁' := x.val⁻¹ * y * x.val
  have hyV := hKV hy
  have hmy : normOneMultiplier D'.rationalInvolution y = 1 :=
    Units.val_eq_one.mp (multiplier_eq_one_of_isElliptic D' C' hyV.1 hyV.2)
  have hmz : z ∈ G₊' := by
    change normOneMultiplier D'.rationalInvolution z = 1
    simp only [z, map_mul, map_inv, hmy, mul_one, inv_mul_cancel]
  have hc := one_le_norm_distinguished_last D' C' x
  have hz := one_le_norm_distinguished_last D' C' ⟨z, hmz⟩
  have hH : 1 ≤ entry z ^ 2 := by
    simpa only [one_pow] using pow_le_pow_left₀ (zero_le_one : (0 : ℝ) ≤ 1) hz 2
  have hεx : ε * entry x.val ^ 2 ≤ entry z := hbound x y hy
  have hεx' := pow_le_pow_left₀ (by positivity) hεx 2
  rw [mul_pow, ← pow_mul] at hεx'
  have hBH : entry x.val ^ 4 ≤ B * (entry z ^ 2) := calc
    _ ≤ (ε ^ 2)⁻¹ * (entry z ^ 2) := by
      rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hε), mul_comm]
      exact hεx'
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hH)
  have hzInv : z⁻¹ = x.val⁻¹ * y⁻¹ * x.val := by simp [z, mul_assoc]
  rw [← hzInv]
  refine (hdec z hmz hH).trans ?_
  simpa only [L, mul_assoc] using
    mul_le_mul_of_nonneg_left (harris_decay_le_radial_weight hc hH hB hBH) hM

omit [IsScalarTower E F A] in
private theorem exists_multiplier_coset_representative :
    ∃ t : G₁', ∀ x : G₁', x ∈ G₊' ∨ t⁻¹ * x ∈ G₊' := by
  by_cases h : ∃ t : G₁', t ∉ G₊'
  · obtain ⟨t, ht⟩ := h
    refine ⟨t, fun x => or_iff_not_imp_left.mpr fun hx => ?_⟩
    let m := normOneMultiplier D'.rationalInvolution
    have hneg (z : G₁') (hz : z ∉ G₊') : (m z : ℝ) = -1 := by
      apply (normOneMultiplier_eq_one_or_neg_one _ z).resolve_left
      intro hz'
      exact hz (Units.val_eq_one.mp hz')
    change m (t⁻¹ * x) = 1
    rw [← Units.val_eq_one, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val,
      hneg t ht, hneg x hx]
    norm_num
  · exact ⟨1, fun x => Or.inl (not_not.mp (fun hx => h ⟨x, hx⟩))⟩

private theorem exists_integrable_conjugacy_bound (μ : Measure G₁') [μ.IsHaarMeasure]
    (hr : 0 < r) (b : G₁' → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hdec : ∀ g : G₁', g ∈ G₊' → 1 ≤ entry g ^ 2 → ‖b g⁻¹‖ ≤
      M * ((entry g ^ 2) ^ (-((r : ℝ) / 2)) * (1 + Real.log (entry g ^ 2)) ^ (-(2 : ℝ))))
    {K : Set G₁'} (hK : IsCompact K) (hKV : K ⊆ V') :
    ∃ W : G₁' → ℝ, Integrable W μ ∧ ∀ y ∈ K, ∀ x : G₁', ‖b (x⁻¹ * y⁻¹ * x)‖ ≤ W x := by
  let : Module.Finite ℚ A := D'.finite_rat
  let : SecondCountableTopology G₁' := secondCountableTopology_normOne _
  obtain ⟨t, ht⟩ := exists_multiplier_coset_representative D'
  let c (y : G₁') := t⁻¹ * y * t
  have hc : Continuous c := (continuous_const.mul continuous_id).mul continuous_const
  let K' := K ∪ c '' K
  have hK' : IsCompact K' := hK.union (hK.image hc)
  have hKV' : K' ⊆ V' := by
    rintro y (hy | ⟨z, hz, rfl⟩)
    · exact hKV hy
    · have hconj : IsConj z.val (c z).val :=
        isConj_iff.mpr ⟨t.val⁻¹, by simp [c]⟩
      have hs := isStablyConjugate_of_isConj D' hconj
      exact ⟨(hKV hz).1.of_isStablyConjugate D' C' hs,
        (isElliptic_iff_of_isStablyConjugate D' C' hs).mp (hKV hz).2⟩
  obtain ⟨L, hL, hbound⟩ :=
    exists_coefficient_bound_on_multiplier_one D' C' b hM hdec hK' hKV'
  let w (x : G₁') := harrisBallEllipticWeight r (entry x)
  let W := (G₊' : Set G₁').indicator (fun x => L * w x)
  have hw : IntegrableOn w G₊' μ := by
    have he : MeasurableEmbedding ((↑) : G₊' → G₁') :=
      (isOpen_normOneUnitary _).isOpenEmbedding_subtypeVal.measurableEmbedding
    have hmap := he.map_comap μ
    rw [Subtype.range_coe] at hmap
    change Integrable w (μ.restrict G₊')
    rw [← hmap]
    exact he.integrable_map_iff.mpr (integrable_harrisWeight_on_multiplier_one D' C' μ hr)
  have hW : Integrable W μ := (integrable_indicator_iff
    (isOpen_normOneUnitary _).measurableSet).mpr (hw.const_mul L)
  have hW₀ (x : G₁') : 0 ≤ W x :=
    indicator_nonneg (fun _ _ => mul_nonneg hL (harrisBallEllipticWeight_nonneg _ _)) _
  refine ⟨fun x => W x + W (t⁻¹ * x), hW.add (hW.comp_mul_left t⁻¹), fun y hy x => ?_⟩
  rcases ht x with hx | hx
  · exact (hbound ⟨x, hx⟩ y (Or.inl hy)).trans (by
      change L * w x ≤ W x + W (t⁻¹ * x)
      rw [show W x = L * w x from indicator_of_mem hx _]
      exact le_add_of_nonneg_right (hW₀ _))
  · have hxy : (t⁻¹ * x)⁻¹ * (c y)⁻¹ * (t⁻¹ * x) = x⁻¹ * y⁻¹ * x := by
      simp [c, mul_assoc]
    rw [← hxy]
    exact (hbound ⟨t⁻¹ * x, hx⟩ (c y) (Or.inr ⟨y, hy, rfl⟩)).trans (by
      change L * w (t⁻¹ * x) ≤ W x + W (t⁻¹ * x)
      rw [show W (t⁻¹ * x) = L * w (t⁻¹ * x) from indicator_of_mem hx _]
      exact le_add_of_nonneg_left (hW₀ _))

private theorem conjugacy_integral_of_last_entry_decay (μ : Measure G₁') [μ.IsHaarMeasure]
    (hr : 0 < r) (b : G₁' → ℂ) (hb : Continuous b) {M : ℝ} (hM : 0 ≤ M)
    (hdec : ∀ g : G₁', g ∈ G₊' → 1 ≤ entry g ^ 2 → ‖b g⁻¹‖ ≤
      M * ((entry g ^ 2) ^ (-((r : ℝ) / 2)) * (1 + Real.log (entry g ^ 2)) ^ (-(2 : ℝ)))) :
    let k (x y : G₁') := b (x⁻¹ * y⁻¹ * x)
    (∀ y ∈ V', Integrable (fun x => k x y) μ) ∧
      (∀ K ⊆ V', IsCompact K → ∃ L : ℝ, ∀ y ∈ K, (∫ x, ‖k x y‖ ∂μ) ≤ L) ∧
      ContinuousOn (fun y => ∫ x, k x y ∂μ) V' := by
  let : Module.Finite ℚ A := D'.finite_rat
  let : LocallyCompactSpace G₁' := locallyCompactSpace_normOne _
  let : SecondCountableTopology G₁' := secondCountableTopology_normOne _
  let k (x y : G₁') := b (x⁻¹ * y⁻¹ * x)
  have hkx (y : G₁') : Continuous (fun x => k x y) :=
    hb.comp ((continuous_inv.mul continuous_const).mul continuous_id)
  have hky (x : G₁') : Continuous (fun y => k x y) :=
    hb.comp ((continuous_const.mul continuous_inv).mul continuous_const)
  have hMajor {K : Set G₁'} := exists_integrable_conjugacy_bound D' C' μ hr b hM hdec (K := K)
  have hi (y : G₁') (hy : y ∈ V') : Integrable (fun x => k x y) μ := by
    obtain ⟨W, hW, hbound⟩ := hMajor (isCompact_singleton (x := y)) (singleton_subset_iff.mpr hy)
    exact hW.mono' (hkx y).aestronglyMeasurable
      (Filter.Eventually.of_forall (hbound y (mem_singleton y)))
  refine ⟨hi, fun K hKV hK => ?_, fun y hy => ?_⟩
  · obtain ⟨W, hW, hbound⟩ := hMajor hK hKV
    exact ⟨∫ x, W x ∂μ, fun y hy => integral_mono (hi y (hKV hy)).norm hW (hbound y hy)⟩
  · obtain ⟨K, hK, hKy, hKV⟩ := exists_compact_subset (harrisNormOneRegularEllipticOpen D' C') hy
    obtain ⟨W, hW, hbound⟩ := hMajor hK hKV
    have hKnear : ∀ᶠ z in 𝓝 y, z ∈ K := mem_interior_iff_mem_nhds.mp hKy
    have hF : ContinuousAt (fun y => ∫ x, k x y ∂μ) y :=
      continuousAt_of_dominated (Filter.Eventually.of_forall fun z => (hkx z).aestronglyMeasurable)
        (hKnear.mono fun z hz => Filter.Eventually.of_forall (hbound z hz)) hW
        (Filter.Eventually.of_forall fun x => (hky x).continuousAt)
    exact hF.continuousWithinAt

end SuccessorRank

/-- The regular elliptic inverse coefficient integrals are absolutely convergent,
locally bounded in absolute integral, and continuous in the elliptic parameter. -/
theorem harrisNormOneCoefficientEllipticConvergence :
    HarrisNormOneCoefficientEllipticConvergenceStatement.{u,v,w,h} D C := by
  have hn := D.rank_gt_one
  obtain ⟨r, hr⟩ : ∃ r : ℕ, n = r + 2 := ⟨n - 2, by omega⟩
  subst n
  intro χ μ hμ P x d hP hχ hnorm
  let : IsHaarMeasure μ := hμ
  let : Module.Finite ℚ A := D.finite_rat
  obtain ⟨M, hM, hdec⟩ := exists_harrisNormOneCoefficientPositiveDecay D C P hχ μ hP x x
  let b (g : normOne D.rationalInvolution) :=
    (d : ℂ) * ⟪(x : P.Space), P.action g.val⁻¹ (x : P.Space)⟫_ℂ
  have hb : Continuous b := by
    exact continuous_const.mul (continuous_const.inner
      (P.continuous_action.comp ((continuous_subtype_val.inv).prodMk continuous_const)))
  refine conjugacy_integral_of_last_entry_decay D C μ (Nat.succ_pos r) b hb
    (M := ‖(d : ℂ)‖ * M) (by positivity) fun g hg _ => ?_
  have h := hdec ⟨g, hg⟩
  have hg : (g⁻¹ : normOne D.rationalInvolution).val⁻¹ = g.val := inv_inv _
  change ‖(d : ℂ) * ⟪(x : P.Space),
    P.action (g⁻¹ : normOne D.rationalInvolution).val⁻¹ (x : P.Space)⟫_ℂ‖ ≤ _
  rw [norm_mul, hg]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (norm_nonneg (d : ℂ))

end Langlands.Shimura.KottwitzReal
