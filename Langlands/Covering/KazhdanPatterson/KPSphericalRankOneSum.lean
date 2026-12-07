import Langlands.Covering.KazhdanPatterson.KPSphericalRankOne
import Langlands.Covering.KazhdanPatterson.KPSimpleBruhatTorus

/-! # The rank-one spherical integral as a sum over `F / 𝒪`

For a nonarchimedean local field `F` with valuation ring `𝒪`, this module writes the integral
over `F` of an integrable function invariant under translation by `𝒪` as a sum over `F / 𝒪`,
proves the integrability of the shell functions of `integral_eq_of_shell`, and deduces the sum
of the rank-one spherical integrand over `F / 𝒪`. See the paired Markdown. -/

noncomputable section

open scoped NNReal ENNReal
open MeasureTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (permutation simpleReflection)
open GeneralLinear.Iwasawa (diagonalUnits)
open GeneralLinear.PositiveSpherical (residueUnit)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

section Quotient

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The valuation ring `𝒪` of `F` as an additive subgroup of `F`. -/
def integerAddSubgroup : AddSubgroup F :=
  (ValuativeRel.valuation F).integer.toAddSubgroup

variable {F}

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem mem_integerAddSubgroup_iff {x : F} :
    x ∈ integerAddSubgroup F ↔ x ∈ (ValuativeRel.valuation F).integer :=
  Iff.rfl

theorem isOpen_integerAddSubgroup : IsOpen (integerAddSubgroup F : Set F) :=
  Valuation.isOpen_integer (v := ValuativeRel.valuation F)

theorem isCompact_integerAddSubgroup : IsCompact (integerAddSubgroup F : Set F) :=
  IsNonarchimedeanLocalField.isCompact_closedBall F 1

/-- Every element of `F` lies in `π^{-j} 𝒪` for some `j`, and the image of each of these
compact sets in the discrete quotient `F / 𝒪` is finite, so `F / 𝒪` is countable. -/
theorem countable_quotient_integerAddSubgroup {π : Fˣ} (hπ : FML.ord F (π : F) = 1) :
    Countable (F ⧸ integerAddSubgroup F) := by
  have : DiscreteTopology (F ⧸ integerAddSubgroup F) :=
    QuotientAddGroup.discreteTopology isOpen_integerAddSubgroup
  let B : ℕ → Set F := fun j =>
    (fun c : F => (π : F) ^ j * c) ⁻¹' (integerAddSubgroup F : Set F)
  have hB : ∀ j, IsCompact (B j) := fun j =>
    (Homeomorph.mulLeft₀ ((π : F) ^ j) (pow_ne_zero _ π.ne_zero)).isCompact_preimage.mpr
      isCompact_integerAddSubgroup
  have hcov : ∀ x : F, ∃ j, x ∈ B j := by
    intro x
    by_cases hx : x = 0
    · refine ⟨0, ?_⟩
      show (π : F) ^ 0 * x ∈ integerAddSubgroup F
      rw [hx, mul_zero]
      exact (integerAddSubgroup F).zero_mem
    obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp ((FML.ord_ne_top_iff F).mpr hx)
    refine ⟨(-e).toNat, ?_⟩
    show (π : F) ^ (-e).toNat * x ∈ (ValuativeRel.valuation F).integer
    rw [← FML.ord_nonneg_iff_mem_integer, FML.ord_mul, (FML.ord F).map_pow, hπ, ← he,
      nsmul_one, ← WithTop.coe_natCast, ← WithTop.coe_add, ← WithTop.coe_zero,
      WithTop.coe_le_coe]
    omega
  have hfin : ∀ j, ((QuotientAddGroup.mk : F → F ⧸ integerAddSubgroup F) '' B j).Finite :=
    fun j => ((hB j).image QuotientAddGroup.continuous_mk).finite_of_discrete
  have huniv : (⋃ j, (QuotientAddGroup.mk : F → F ⧸ integerAddSubgroup F) '' B j) =
      Set.univ := by
    refine Set.eq_univ_of_forall fun y => ?_
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨j, hj⟩ := hcov x
    exact Set.mem_iUnion.mpr ⟨j, x, hj, rfl⟩
  apply Set.countable_univ_iff.mp
  rw [← huniv]
  exact Set.countable_iUnion fun j => (hfin j).countable

/-- **Sum over `F / 𝒪`.** If `φ` is integrable and invariant under translation by `𝒪`, then
`∫_F φ = ∑_{y ∈ F / 𝒪} vol(𝒪) φ(y₀)`, where `y₀` is the chosen representative of `y`. -/
theorem hasSum_measure_integer_mul_of_integrable [MeasurableSpace F] [BorelSpace F]
    (μF : Measure F) [μF.IsAddHaarMeasure] {π : Fˣ} (hπ : FML.ord F (π : F) = 1)
    {φ : F → ℂ} (hφ : Integrable φ μF)
    (hinv : ∀ z a, a ∈ integerAddSubgroup F → φ (z + a) = φ z) :
    HasSum (fun y : F ⧸ integerAddSubgroup F =>
        ((μF (integerAddSubgroup F : Set F)).toReal : ℂ) * φ (Quotient.out y))
      (∫ z, φ z ∂μF) := by
  have := countable_quotient_integerAddSubgroup hπ
  let O : Set F := integerAddSubgroup F
  let C : F ⧸ integerAddSubgroup F → Set F := fun y => (fun a => Quotient.out y + a) '' O
  have hOm : MeasurableSet O := isOpen_integerAddSubgroup.measurableSet
  have hCeq : ∀ y, C y = (fun z => -Quotient.out y + z) ⁻¹' O := by
    intro y
    ext z
    simp only [C, Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rwa [neg_add_cancel_left]
    · intro h
      exact ⟨_, h, add_neg_cancel_left _ _⟩
  have hCm : ∀ y, MeasurableSet (C y) := fun y => by
    rw [hCeq]
    exact (measurable_const_add _) hOm
  have hCd : Pairwise (Function.onFun Disjoint C) := by
    intro y y' hyy'
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨a', ha', h⟩
    apply hyy'
    have h' : Quotient.out y' + a' = Quotient.out y + a := h
    have hq : (QuotientAddGroup.mk (Quotient.out y) : F ⧸ integerAddSubgroup F) =
        QuotientAddGroup.mk (Quotient.out y') := by
      rw [QuotientAddGroup.eq]
      have e : -Quotient.out y + Quotient.out y' = a - a' := by linear_combination h'
      rw [e]
      exact (integerAddSubgroup F).sub_mem ha ha'
    have e1 : (QuotientAddGroup.mk (Quotient.out y) : F ⧸ integerAddSubgroup F) = y :=
      Quotient.out_eq y
    have e2 : (QuotientAddGroup.mk (Quotient.out y') : F ⧸ integerAddSubgroup F) = y' :=
      Quotient.out_eq y'
    rw [← e1, ← e2, hq]
  have hCu : (⋃ y, C y) = Set.univ := by
    refine Set.eq_univ_of_forall fun z => Set.mem_iUnion.mpr ?_
    let y : F ⧸ integerAddSubgroup F := QuotientAddGroup.mk z
    refine ⟨y, -Quotient.out y + z, ?_, add_neg_cancel_left _ _⟩
    have hy : (QuotientAddGroup.mk (Quotient.out y) : F ⧸ integerAddSubgroup F) =
        QuotientAddGroup.mk z := Quotient.out_eq y
    exact QuotientAddGroup.eq.mp hy
  have h1 := hasSum_integral_iUnion (μ := μF) (f := φ) hCm hCd (by rw [hCu]; exact hφ.integrableOn)
  rw [hCu, Measure.restrict_univ] at h1
  have h2 : (fun y => ∫ z in C y, φ z ∂μF) =
      fun y => ((μF (integerAddSubgroup F : Set F)).toReal : ℂ) * φ (Quotient.out y) := by
    funext y
    rw [(measurePreserving_add_left μF _).setIntegral_image_emb (measurableEmbedding_addLeft _) φ O,
      setIntegral_congr_fun hOm (fun a ha => hinv (Quotient.out y) a ha), setIntegral_const,
      Complex.real_smul, measureReal_def]
  rwa [h2] at h1

/-- The shell functions of `integral_eq_of_shell` are integrable. If such a function were not
integrable, its Bochner integral would vanish, so the value `S` at the integers would be `0`,
and then the function would vanish identically. -/
theorem integrable_of_shell {π : Fˣ} (hπ : FML.ord F (π : F) = 1) [MeasurableSpace F]
    [BorelSpace F] (μF : Measure F) [μF.IsAddHaarMeasure] {n : ℕ} (hn : 0 < n) (φ : F → ℂ) (S l : ℂ) (hl : ‖l‖ < 1)
    (h0 : ∀ c, (0 : WithTop ℤ) ≤ FML.ord F c → φ c = S)
    (hz : ∀ (c : F) (e : ℤ), FML.ord F c = e → e < 0 → ¬ (n : ℤ) ∣ e → φ c = 0)
    (hj : ∀ (c : F) (j : ℕ), FML.ord F c = ((-((n * (j + 1) : ℕ) : ℤ) : ℤ) : WithTop ℤ) →
      φ c = (((residueUnit F : ℝ≥0) : ℂ) ^ (n * (j + 1)))⁻¹ * l ^ (j + 1) * S) :
    Integrable φ μF := by
  by_contra hni
  have hint := integral_undef hni
  rw [integral_eq_of_shell hπ μF hn φ S l hl h0 hz hj] at hint
  have hm : ((μF ((ValuativeRel.valuation F).integer : Set F)).toReal : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨?_, ?_⟩)
    · exact (isOpen_integerAddSubgroup.measure_pos μF
        ⟨0, (integerAddSubgroup F).zero_mem⟩).ne'
    · exact isCompact_integerAddSubgroup.measure_lt_top.ne
  have hq : (1 : ℝ) < ((residueUnit F : ℝ≥0) : ℝ) := by
    rw [GeneralLinear.PositiveSpherical.residueUnit_val, NNReal.coe_natCast]
    exact_mod_cast LocalField.residueCardinality_gt_one F
  have hq0 : 0 < ((residueUnit F : ℝ≥0) : ℝ) := by linarith
  have hq1 : (1 : ℂ) - ((residueUnit F : ℝ≥0) : ℂ)⁻¹ * l ≠ 0 := by
    intro h
    have h' : ((residueUnit F : ℝ≥0) : ℂ)⁻¹ * l = 1 := by linear_combination -h
    have hnorm := congrArg norm h'
    rw [norm_mul, norm_inv, norm_one,
      show ((residueUnit F : ℝ≥0) : ℂ) = (((residueUnit F : ℝ≥0) : ℝ) : ℂ) from rfl,
      Complex.norm_real, Real.norm_of_nonneg hq0.le] at hnorm
    have hinv1 : ((residueUnit F : ℝ≥0) : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
    have hinv0 : 0 < ((residueUnit F : ℝ≥0) : ℝ)⁻¹ := inv_pos.mpr hq0
    nlinarith [norm_nonneg l]
  have hl1 : (1 : ℂ) - l ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    rw [← h, norm_one] at hl
    exact lt_irrefl _ hl
  have hS : S = 0 := by
    rcases mul_eq_zero.mp hint with h | h
    · rcases mul_eq_zero.mp h with h' | h'
      · exact absurd h' hm
      · rcases div_eq_zero_iff.mp h' with h'' | h''
        · exact absurd h'' hq1
        · exact absurd h'' hl1
    · exact h
  apply hni
  have hφ0 : φ = 0 := by
    funext c
    by_cases hc : (0 : WithTop ℤ) ≤ FML.ord F c
    · rw [h0 c hc, hS]
      rfl
    · obtain ⟨e, he⟩ : ∃ e : ℤ, (e : WithTop ℤ) = FML.ord F c :=
        WithTop.ne_top_iff_exists.mp fun h => hc (h ▸ le_top)
      have hneg : e < 0 := by
        by_contra h
        apply hc
        rw [← he]
        exact_mod_cast not_lt.mp h
      by_cases hdvd : (n : ℤ) ∣ e
      · obtain ⟨k, hk⟩ := hdvd
        have hk' : k < 0 := by
          by_contra h
          have := mul_nonneg (Int.natCast_nonneg n) (not_lt.mp h)
          linarith
        have ht : (((-k - 1).toNat : ℕ) : ℤ) + 1 = -k := by omega
        rw [hj c (-k - 1).toNat ?_, hS, mul_zero]
        · rfl
        · rw [← he, WithTop.coe_inj]
          push_cast
          rw [ht, hk]
          ring
      · rw [hz c e he.symm hneg hdvd]
        rfl
  rw [hφ0]
  exact integrable_zero _ _ _

end Quotient

section Values

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  {hn : (n : F) ≠ 0} {k k' : Fin (m + 1)} (hk : k.val + 1 = k'.val)

namespace KPPrincipalSeriesCharacter

variable (P : KPPrincipalSeriesCharacter σ D ε)

/-- The rank-one integral of a spherical vector of a canonical tame datum as a sum over
`F / 𝒪`: `∑_{y ∈ F / 𝒪} S_f(g⁻¹ x̃(y₀)) = (1 - q⁻¹ λ) / (1 - λ) S_f(1)` with `λ = χ_{k k'}(π)`,
where `y₀` is the chosen representative of `y`. -/
theorem hasSum_scalarValue_inv_mul_kpTransvectionLift {c : ℤ}
    (hD : IsKPNormalizedIntegralSplitData σ D hn) (hP : P.IsCanonicalTame σ D c)
    {f : letI := D.topology; (P.principalSeries hn).obj}
    (hf : letI := D.topology;
      f ∈ fixedVectors (P.principalSeries hn).obj.representation D.lift.range)
    {g : σ.Extension} (hg : projection σ g = permutation (m + 1) F (simpleReflection k k'))
    (hgK : g ∈ D.lift.range) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (m + 1) → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)
    (hunit : ∀ u v : Fˣ, u ∈ FML.unitGroup F → v ∈ FML.unitGroup F → H u v = 1)
    (htest : ∀ (a : Fˣ) (e : ℤ), FML.ord F (a : F) = e → ¬ (n : ℤ) ∣ e →
      ∃ u ∈ FML.unitGroup F, H u a ≠ 1)
    {π : Fˣ} (hπ : FML.ord F (π : F) = 1)
    (hl : ‖((kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k' π : ℂˣ) : ℂ)‖ < 1) :
    HasSum (fun y : F ⧸ integerAddSubgroup F =>
        P.scalarValue hn f (g⁻¹ * kpTransvectionLift σ hn hk (Quotient.out y)))
      (((1 - ((residueUnit F : ℝ≥0) : ℂ)⁻¹ *
            ((kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k' π : ℂˣ) : ℂ)) /
          (1 - ((kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k' π : ℂˣ) : ℂ))) *
        P.scalarValue hn f 1) := by
  let : MeasurableSpace F := borel F
  have : BorelSpace F := ⟨rfl⟩
  let μF : Measure F := Measure.addHaar
  have : μF.IsAddHaarMeasure := inferInstanceAs (Measure.addHaar : Measure F).IsAddHaarMeasure
  let φ : F → ℂ := fun z => P.scalarValue hn f (g⁻¹ * kpTransvectionLift σ hn hk z)
  have hnpos : 0 < n := Nat.pos_of_ne_zero fun h => hn (by rw [h, Nat.cast_zero])
  have hinv : ∀ z a, a ∈ integerAddSubgroup F → φ (z + a) = φ z := by
    intro z a ha
    simp only [φ]
    rw [kpTransvectionLift_add, ← mul_assoc,
      P.scalarValue_mul_of_mem_fixedVectors hn hf _ (hD.kpTransvectionLift_mem hk ha)]
  have hint : Integrable φ μF := by
    refine integrable_of_shell hπ μF hnpos φ (P.scalarValue hn f 1)
      ((kpRootPowerCharacter σ H c n hA hσ P.centralCharacter k k' π : ℂˣ) : ℂ) hl ?_ ?_ ?_
    · intro z hz
      exact P.scalarValue_inv_mul_kpTransvectionLift_of_mem_integer hk hD hf hgK
        ((FML.ord_nonneg_iff_mem_integer F z).mp hz)
    · intro z e hze he hnd
      show P.scalarValue hn f (g⁻¹ * kpTransvectionLift σ hn hk z) = _
      have hz0 := ne_zero_of_ord_eq hze
      obtain ⟨u, hu, hne⟩ := htest (Units.mk0 z hz0) e hze hnd
      rw [P.scalarValue_inv_mul_kpTransvectionLift_eq_torus hk hD hf hgK
        (inv_mem_integer_of_ord_eq_neg hze he)]
      have h := P.scalarValue_kpRankOneTorus_eq_zero hk hD hP hf hg H hσ hunit hu hne
      rw [Units.val_mk0] at h
      exact h
    · intro z j hzj
      show P.scalarValue hn f (g⁻¹ * kpTransvectionLift σ hn hk z) = _
      have hneg : -((n * (j + 1) : ℕ) : ℤ) < 0 := by
        have : 0 < n * (j + 1) := Nat.mul_pos hnpos (Nat.succ_pos j)
        omega
      have hz0 := ne_zero_of_ord_eq hzj
      set u : Fˣ := Units.mk0 z hz0 * (π ^ (j + 1)) ^ n with hudef
      have huF : (u : F) = z * ((π : F) ^ (j + 1)) ^ n := by
        simp only [hudef, Units.val_mul, Units.val_mk0, Units.val_pow_eq_pow_val]
      have hu : u ∈ FML.unitGroup F := by
        rw [FML.mem_unitGroup_iff_ord_eq_zero F, huF, FML.ord_mul, ← pow_mul,
          (FML.ord F).map_pow, hπ, hzj, nsmul_one, ← WithTop.coe_natCast, ← WithTop.coe_add,
          ← WithTop.coe_zero, WithTop.coe_inj]
        push_cast
        ring
      have hzu : z = (((π : F) ^ (j + 1))⁻¹) ^ n * u := by
        have hπ0 : ((π : F) ^ (j + 1)) ^ n ≠ 0 := pow_ne_zero _ (pow_ne_zero _ π.ne_zero)
        rw [huF, inv_pow, mul_comm, mul_assoc, mul_inv_cancel₀ hπ0, mul_one]
      rw [P.scalarValue_inv_mul_kpTransvectionLift_eq_torus hk hD hf hgK
        (inv_mem_integer_of_ord_eq_neg hzj hneg), hzu,
        P.scalarValue_kpRankOneTorus_pow_mul hk hD hf hg hgK H hA hσ hπ (j + 1) hu]
  have hsum := hasSum_measure_integer_mul_of_integrable μF hπ hint hinv
  have hval := P.integral_scalarValue_inv_mul_kpTransvectionLift hk hD hP hf hg hgK H hA hσ
    hunit htest hπ hl μF
  have hm : ((μF (integerAddSubgroup F : Set F)).toReal : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨?_, ?_⟩)
    · exact (isOpen_integerAddSubgroup.measure_pos μF
        ⟨0, (integerAddSubgroup F).zero_mem⟩).ne'
    · exact isCompact_integerAddSubgroup.measure_lt_top.ne
  have h := hsum.mul_left ((μF (integerAddSubgroup F : Set F)).toReal : ℂ)⁻¹
  rw [show (∫ z, φ z ∂μF) = _ from hval] at h
  convert h using 1
  · funext y
    rw [← mul_assoc, inv_mul_cancel₀ hm, one_mul]
  · have e : ((μF ((ValuativeRel.valuation F).integer : Set F)).toReal : ℂ) =
        ((μF (integerAddSubgroup F : Set F)).toReal : ℂ) := rfl
    rw [e]
    simp only [← mul_assoc, inv_mul_cancel₀ hm, one_mul]

end KPPrincipalSeriesCharacter

end Values

end Langlands.KazhdanPatterson
