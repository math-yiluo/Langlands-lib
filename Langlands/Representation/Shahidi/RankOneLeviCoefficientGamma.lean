import Langlands.Representation.Shahidi.RankOneLowerJacquet
import Langlands.Representation.Shahidi.RankOneGaussGamma
import Langlands.Representation.Shahidi.LeviLocalCoefficient
import Langlands.Representation.RankinSelberg.EqualRankSwapEquations

/-! # The scalar computation of the rank-one Levi local coefficient -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types true

namespace Langlands.Shahidi

open GeneralLinear GodementJacquet HarmonicAnalysis LocalFactor.PadicAbelian MeasureTheory
  RankinSelberg Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
local notation "q" => F.canonicalTopologicalData.residueCardinality
private local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
private local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
private local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
private local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
private local instance fieldNonarchimedean : NonarchimedeanRing F.Carrier := by
  convert! ValuativeRel.nonarchimedeanRing F.Carrier
  exact Valuation.toTopologicalSpace_eq _
private local instance fieldSecondCountable : SecondCountableTopology F.Carrier :=
  (T).secondCountableTopology
private local instance fieldMeasurable : MeasurableSpace F.Carrier := borel _
private local instance fieldBorel : BorelSpace F.Carrier := ⟨rfl⟩

local notation "Mat" => Matrix (Fin 1) (Fin 1) F.Carrier
local notation "w" => blockWeyl 1 1 F.Carrier
local notation "hpos" => Nat.zero_lt_one

private theorem rankOneJacquetMatrixLattice_mono :
    Monotone (rankOneJacquetMatrixLattice F) := by
  intro d e hde X hx
  exact (T).additiveLattice_mono hde (show X 0 0 ∈ (T).additiveLattice d from hx)

private theorem rankOneJacquetMatrixLattice_cofinal {K : Set Mat} (hK : IsCompact K) :
    ∃ d : ℤ, K ⊆ rankOneJacquetMatrixLattice F d := by
  have hcover : K ⊆ ⋃ d : ℤ, (rankOneJacquetMatrixLattice F d : Set Mat) := by
    intro X _
    by_cases hX : X 0 0 = 0
    · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      change X 0 0 ∈ (T).additiveLattice 0
      rw [hX]
      exact ((T).additiveLattice 0).zero_mem
    · refine Set.mem_iUnion.mpr ⟨-((T).ord (X 0 0)), ?_⟩
      change (T).discreteValuation (X 0 0) ≤ WithZero.exp (-((T).ord (X 0 0)))
      exact (gauss_valuation_le_exp_iff T hX _).mpr (by omega)
  exact hK.elim_directed_cover _ (fun d => (rankOneJacquetMatrixLattice F d).isOpen)
    hcover (fun a b => ⟨max a b, rankOneJacquetMatrixLattice_mono F (le_max_left a b),
      rankOneJacquetMatrixLattice_mono F (le_max_right a b)⟩)

private theorem rankOneJacquetCutoff_integral (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : AdditiveHaarMeasure F.Carrier) {d : ℤ} (hd : (T).additiveConductor ψ ≤ d) :
    let m := (T).additiveConductor ψ
    (∫ y in ((T).additiveLattice d : Set F.Carrier),
      ψ.complex (-y) * cosetTest T m 0 y ∂ν.measure) =
        ((ν.measure ((T).additiveLattice m : Set F.Carrier)).toReal : ℂ) := by
  dsimp only
  let m := (T).additiveConductor ψ
  let S := ((T).additiveLattice m : Set F.Carrier)
  rw [cosetTest_coe, coset_zero]
  have he (y : F.Carrier) :
      ψ.complex (-y) * S.indicator (fun _ => (1 : ℂ)) y =
        S.indicator (fun _ => (1 : ℂ)) y := by
    by_cases hy : y ∈ S
    · have hψ := (T).additiveConductor_spec ψ
      have h := hψ.1 (-y) (((T).additiveLattice m).neg_mem hy)
      simp only [Set.indicator_of_mem hy, UnitaryAdditiveCharacter.complex_apply, h,
        Circle.coe_one, mul_one]
    · rw [Set.indicator_of_notMem hy, mul_zero]
  rw [funext he, setIntegral_indicator (additiveLattice_measurableSet T m),
    Set.inter_eq_right.mpr ((T).additiveLattice_mono hd : S ⊆ (T).additiveLattice d)]
  rw [integral_const, measureReal_def, Measure.restrict_apply_univ, Complex.real_smul, mul_one]

variable {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear 1 F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear 1 F.Carrier) V₂)

/-- In rank one the coefficient for two scalar actions agrees with the
scalar gamma factor of the character ratio, with the second central sign. -/
def RankOneLeviScalarComparison
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : SelfDualHaar T ψ)
    (χ : Quasicharacter F.Carrier) (ω₂ : F.Carrierˣ →* ℂˣ) : Prop :=
  ∀ C G : RatFunc ℂ,
    (T).IsLeviShahidiLocalCoefficient π₁ π₂ ψ
      (rectangularMeasure ν.val 1 1) (rectangularMeasure ν.val 1 1) (rectangularMeasure ν.val 1 1) C →
    IsRankOneScalarGammaEquation F ψ χ ν.val G →
    C = (ω₂ (-1) : ℂ) • G

private theorem exists_apply_eq_one {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (ℓ : V →ₗ[ℂ] ℂ) (hℓ : ℓ ≠ 0) : ∃ v, ℓ v = 1 := by
  have h : ∃ v, ℓ v ≠ 0 := by
    by_contra! h
    exact hℓ (LinearMap.ext h)
  obtain ⟨v, hv⟩ := h
  exact ⟨(ℓ v)⁻¹ • v, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hv]⟩

set_option maxHeartbeats 4200000 in
set_option maxRecDepth 3800 in
/-- The source and swapped truncations determine the existing rational
coefficient on a right real ray. On that same ray the stabilized Gauss
calculation identifies it in the scalar JPSS normalization. -/
theorem rankOneLeviScalarComparison
    (ψ : UnitaryAdditiveCharacter F.Carrier) (ν : SelfDualHaar T ψ)
    (hπ₁ : IsSmooth π₁) (hπ₂ : IsSmooth π₂)
    {ω₁ ω₂ : F.Carrierˣ →* ℂˣ}
    (hω₁ : Classification.HasScalarCharacter π₁ GeneralLinear.scalar ω₁)
    (hω₂ : Classification.HasScalarCharacter π₂ GeneralLinear.scalar ω₂)
    (χ : Quasicharacter F.Carrier) (hχ : ∀ a, χ a = ω₁ a / ω₂ a) :
    RankOneLeviScalarComparison F π₁ π₂ ψ ν χ ω₂ := by
  intro C G hC hG
  obtain ⟨ℓ₁, hℓ₁, ℓ₂, hℓ₂, hn₁, hn₂⟩ := hC.1
  obtain ⟨v₁, hv₁⟩ := exists_apply_eq_one ℓ₁ hn₁
  obtain ⟨v₂, hv₂⟩ := exists_apply_eq_one ℓ₂ hn₂
  obtain ⟨a, hC⟩ := hC.2 ℓ₁ hℓ₁ ℓ₂ hℓ₂ hn₁ hn₂
  obtain ⟨b, d₀, hG⟩ := rankOneJacquetGauss_gamma_on_right F ψ χ ν.val ν.property hG
  have hq := (T).residueCardinality_gt_one
  obtain ⟨c, hc⟩ := (finite_spectralPoint_roots hq (RatFunc.denom_ne_zero G)).bddAbove
  let B := max a (max b c)
  let η₁ : ℂ := ω₁ (-1)
  let η₂ : ℂ := ω₂ (-1)
  have hη₂ : η₂ ≠ 0 := (ω₂ (-1)).ne_zero
  have hsign : η₁ * (χ⁻¹ (-1) : ℂ) = η₂ := by
    rw [quasicharacter_inv_coe, hχ, Units.val_div_eq_div_val, inv_div, ← mul_div_assoc]
    exact mul_div_cancel_left₀ _ (ω₁ (-1)).ne_zero
  let m := (T).additiveConductor ψ
  let φ := cosetTest T m 0
  let μ := rectangularMeasure ν.val 1 1
  have hCden (t : ℝ) (ht : t ∈ Set.Ioi B) : C.denom.eval (spectralPoint q t) ≠ 0 :=
    (hC t (by rw [Complex.ofReal_re]; exact (le_max_left _ _).trans_lt ht)).1
  have hGden (t : ℝ) (ht : t ∈ Set.Ioi B) : G.denom.eval (spectralPoint q t) ≠ 0 :=
    fun ht₀ => not_le_of_gt ((le_max_right _ _).trans (le_max_right _ _) |>.trans_lt ht) (hc ht₀)
  rw [RatFunc.smul_eq_C_mul]
  apply rationalFunction_eq_of_infinite_eval_eq C (RatFunc.C η₂ * G)
    ((fun t : ℝ => spectralPoint q t) '' Set.Ioi B) (infinite_spectralPoints_on_right hq B)
  · rintro _ ⟨t, ht, rfl⟩
    exact hCden t ht
  · rintro _ ⟨t, ht, rfl⟩
    exact (denom_eval_const_mul_ne_zero_iff η₂ hη₂ G _).mpr (hGden t ht)
  · rintro _ ⟨t, ht, rfl⟩
    have htC : a < (t : ℂ).re := by
      rw [Complex.ofReal_re]
      exact (le_max_left _ _).trans_lt ht
    have htG : b < t := ((le_max_left b c).trans (le_max_right a (max b c))).trans_lt ht
    obtain ⟨hconv, hGauss⟩ := hG t htG
    let Φ := Hecke.TestFunction.pullback (tateMatrixScalarHomeomorph F.Carrier) φ
    obtain ⟨f, hf⟩ := exists_equalRankLowerCellSeed F 0 π₁ π₂ t v₁ v₂ hπ₁ hπ₂ Φ
    let f₀ := (T).shahidiSource hpos hpos t π₁ π₂ w⁻¹ f
    let E := (T).shahidiSourceEval hpos hpos t π₁ π₂
    have hmem : E f₀ ∈ (T).shahidiSourceFunctions π₁ π₂ t := ⟨f₀, rfl⟩
    obtain ⟨hne, A, z, z', hA, hz, hz', hzz⟩ := (hC t htC).2.2 (E f₀) hmem
    have hsrc := (hasLeviJacquetIntegral_zero_zero_iff ψ (pairFunctional ℓ₁ ℓ₂) μ (E f₀) z).mp hz
    have htgt := (hasLeviSwappedJacquetIntegral_zero_zero_iff ψ (pairFunctional ℓ₁ ℓ₂) μ A z').mp hz'
    obtain ⟨K, hK, hzK⟩ := hsrc
    obtain ⟨K', hK', hzK'⟩ := htgt
    obtain ⟨dK, hdK⟩ := rankOneJacquetMatrixLattice_cofinal F hK
    obtain ⟨dK', hdK'⟩ := rankOneJacquetMatrixLattice_cofinal F hK'
    let d := max (max dK dK') (max m d₀)
    let L := rankOneJacquetMatrixLattice F d
    have hL : IsCompact (L : Set Mat) := rankOneJacquetMatrixLattice_isCompact F d
    have hKL : K ≤ L := hdK.trans (rankOneJacquetMatrixLattice_mono F (by dsimp only [d]; omega))
    have hK'L : K' ≤ L := hdK'.trans (rankOneJacquetMatrixLattice_mono F (by dsimp only [d]; omega))
    have hmd : m ≤ d := by dsimp only [d]; omega
    have hdd : d₀ ≤ d := by dsimp only [d]; omega
    have hφ (x : F.Carrier) (hx : x ∉ ((T).additiveLattice d : Set F.Carrier)) : φ x = 0 := by
      rw [cosetTest_coe, coset_zero]
      exact Set.indicator_of_notMem (fun hx' => hx ((T).additiveLattice_mono hmd hx')) _
    have hzval := (hzK L hL hKL).2
    have hzval' := (hzK' L hL hK'L).2
    have hz₀ : z ≠ 0 := by
      rw [← hzval, rankOneLowerCell_sourceTruncation F π₁ π₂ t ℓ₁ ℓ₂ v₁ v₂ ν.val ψ hv₁ hv₂ φ f hf d,
        rankOneJacquetCutoff_integral F ψ ν.val hmd]
      exact Complex.ofReal_ne_zero.mpr ((padicLatticeHaar F T).1 ν.val m).2.1.ne'
    have h := rankOneLowerCell_targetTruncation F π₁ π₂ t ℓ₁ ℓ₂ v₁ v₂ ν.val ψ hπ₁ hπ₂
      hω₁ hω₂ χ hχ hv₁ hv₂ φ f hf A hA d (uniformizerUnit T) (uniformizerUnit_ord T) hconv hφ
    rw [hzval', ← rankOneLowerCell_sourceTruncation F π₁ π₂ t ℓ₁ ℓ₂ v₁ v₂ ν.val ψ hv₁ hv₂ φ f hf d,
      hzval, hzz] at h
    have hInv := mul_right_cancel₀ hz₀ h
    have hval := hGauss d hdd (hGden t ht)
    rw [RatFunc.eval_mul (RingHom.id ℂ) (spectralPoint q t) (by
      rw [RatFunc.denom_C, Polynomial.eval₂_one]
      exact one_ne_zero) (hGden t ht), RatFunc.eval_C, RingHom.id_apply]
    apply mul_left_cancel₀ (inv_ne_zero hne)
    rw [inv_mul_cancel₀ hne]
    have hηsq : η₂ * η₂ = 1 := by
      change ((ω₂ (-1) : ℂˣ) : ℂ) * (ω₂ (-1) : ℂ) = 1
      exact congrArg Units.val
        (show ω₂ (-1) * ω₂ (-1) = 1 by rw [← map_mul, neg_one_mul, neg_neg, map_one])
    calc
      1 = η₂ * η₂ := hηsq.symm
      _ = η₂ * (η₁ * (χ⁻¹ (-1) : ℂ)) := by rw [hsign]
      _ = η₁ * rankOneJacquetGauss F ν.val ψ χ t d *
          (η₂ * RatFunc.eval (RingHom.id ℂ) (spectralPoint q t) G) := by rw [← hval]; ring
      _ = _ := by rw [← hInv]

end Langlands.Shahidi
