import Langlands.LocalFactor.Abelian.QuadraticEpsilonStatement
import Langlands.Theta.WeilIndex.QuadraticGaussProof
import Langlands.LocalFactor.Abelian.GaussDual
import Langlands.Global.Hecke.AdelicLattice

/-! # The Hilbert-symbol character in Tate's conductor formula -/

noncomputable section
open MeasureTheory
namespace Langlands.LocalFactor.PadicAbelian
open HarmonicAnalysis LocalClassField Theta
namespace QuadraticEpsilon

private theorem eq_of_positive_multiples {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (h : (r : ℂ) * z = s * w) : z = w := by
  have h' := congrArg norm h
  rw [norm_mul, norm_mul, hz, hw, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hs.le] at h'
  rw [← h'] at h
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') h

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p} (T : F.TopologicalData)
local notation "Character" => @Quasicharacter F.Carrier _ T.topology
local notation "AdditiveCharacter" => @UnitaryAdditiveCharacter F.Carrier _ T.topology
local notation "LocalHaar" => @AdditiveHaarMeasure F.Carrier _ T.topology (@borel F.Carrier T.topology)
local notation "addCharOf" ψ => @UnitaryAdditiveCharacter.toAddChar F.Carrier _ T.topology ψ

private theorem unit_norm (χ : Character) (hu : ∀ v : F.Carrierˣ, ‖(χ v : ℂ)‖ = 1)
    (ψ : AdditiveCharacter) (μ : SelfDualHaar T ψ) :
    ‖langlandsEpsilonAtSelfDual T χ ψ μ (1 / 2)‖ = 1 := by
  let := T.topology
  let := borel F.Carrier
  apply norm_epsilonAt_half T (uniformizerUnit T) χ ((conductorAt_iff T χ _).mpr rfl)
    ψ (T.additiveConductor ψ) μ.val ((additiveConductorAt_iff T ψ _).mpr rfl) hu
  rw [Global.Hecke.selfDualHaar_integerRing T ψ μ, ENNReal.toReal_ofReal]
  exact Real.rpow_nonneg (residueCardinality_pos' T).le _

private theorem positive_shift (χ : Character) (ψ : AdditiveCharacter) (μ : SelfDualHaar T ψ) :
    letI := T.topology
    letI := borel F.Carrier
    ∃ r : ℝ, 0 < r ∧ epsilon T χ ψ μ.val.measure 0 =
      (r : ℂ) * langlandsEpsilonAtSelfDual T χ ψ μ (1 / 2) := by
  let := T.topology
  let := borel F.Carrier
  let D := T.additiveConductor ψ + (T.multiplicativeConductor χ : ℤ)
  refine ⟨Real.exp (-(D : ℝ) * (0 - 1 / 2) * Real.log T.residueCardinality), Real.exp_pos _, ?_⟩
  rw [epsilon, epsilonAt_eq_half_mul, mul_comm, Complex.ofReal_exp]
  unfold D
  push_cast
  rfl

private theorem converges (χ : Character) (hu : ∀ v : F.Carrierˣ, ‖(χ v : ℂ)‖ = 1) :
    ConvergesAt T (uniformizerUnit T) χ⁻¹ (1 - 0) := by
  have hq : 1 < (T.residueCardinality : ℝ) := by exact_mod_cast T.residueCardinality_gt_one
  rw [convergesAt_iff_norm_lt_one, quasicharacter_inv_coe, norm_mul, norm_inv, hu, inv_one,
    one_mul, spectralVariable_one_sub, show spectralVariable T 0 = 1 by simp [spectralVariable],
    inv_one, mul_one, norm_inv, Complex.norm_real, Real.norm_of_nonneg (residueCardinality_pos' T).le]
  exact inv_lt_one_of_one_lt₀ hq

private theorem unramified_lattice (χ : Character) (hχ : ConductorAt T χ 0)
    (hπ : (χ (uniformizerUnit T) : ℂ) = -1) (ψ : AdditiveCharacter) {n : ℤ}
    (hψ : AdditiveConductorAt T (addCharOf ψ) n) (μ : LocalHaar)
    (hs : ConvergesAt T (uniformizerUnit T) χ⁻¹ (1 - 0)) (j : ℕ) (hj : 1 ≤ j) :
    letI := T.topology
    letI := borel F.Carrier
    ∃ r : ℝ, 0 < r ∧ (∫ x in (T.additiveLattice (n + j) : Set F.Carrier),
      gaussIntegrand T χ ψ.toAddChar 0 x ∂μ.measure) =
        (r : ℂ) * epsilonAt T (uniformizerUnit T) χ ψ.toAddChar μ.measure 0 n 0 := by
  let := T.topology
  let := borel F.Carrier
  let q := (T.residueCardinality : ℝ)
  have hq : 0 < q := residueCardinality_pos' T
  have hx : (χ⁻¹ (uniformizerUnit T) : ℂ) * spectralVariable T (1 - 0) = ((-1 : ℂ) * q)⁻¹ := by
    rw [quasicharacter_inv_coe, hπ, spectralVariable_one_sub,
      show spectralVariable T 0 = 1 by simp [spectralVariable], inv_one, mul_one, mul_inv]
  have hm : ((μ.measure (integralUnits T)).toReal : ℂ) =
      (1 - (q : ℂ)⁻¹) * ((μ.measure (integerRing T)).toReal : ℂ) := by
    rw [(haar_integer_units_masses T μ).2.2]
    push_cast
    rfl
  refine ⟨2 / (1 + q⁻¹), by positivity, ?_⟩
  rw [setIntegral_additiveLattice_gauss_unramified T _ (uniformizerUnit_ord T) χ hχ ψ hψ μ hs j hj,
    setIntegral_additiveLattice_gauss_base T _ (uniformizerUnit_ord T) χ ψ hψ μ hs,
    setIntegral_integralUnits_characterExtension T μ χ⁻¹ (conductorAt_inv T χ 0 hχ),
    ite_eq_left rfl, hm, measure_additiveLattice_toReal_coe, hx, inv_zpow, zpow_neg, inv_inv,
    epsilonAt_zero_eq, hπ, show spectralVariable T 0 = 1 by simp [spectralVariable],
    mul_one, mul_one, mul_zpow, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one,
    mul_inv, inv_neg, inv_one, neg_one_mul, sub_neg_eq_add]
  have hd : 1 + (q : ℂ)⁻¹ ≠ 0 := by exact_mod_cast (show 1 + q⁻¹ ≠ 0 by positivity)
  rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_inv, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  rw [show (T.residueCardinality : ℝ) = q from rfl]
  linear_combination ((-1 : ℂ) ^ n * (q : ℂ) ^ n * ((μ.measure (integerRing T)).toReal : ℂ)) *
    (mul_inv_cancel₀ hd).symm

private theorem lattice_eq_ball (d : ℤ) :
    letI := T.valuativeRel
    (T.additiveLattice d : Set F.Carrier) = valuationBall (uniformizerUnit T ^ (-d)) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let e := IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F.Carrier
  ext x
  change T.discreteValuation x ≤ WithZero.exp d ↔
    ValuativeRel.valuation F.Carrier x ≤ ValuativeRel.valuation F.Carrier _
  rw [← e.strictMono.le_iff_le]
  change _ ↔ T.discreteValuation x ≤ T.discreteValuation ((uniformizerUnit T ^ (-d) : F.Carrierˣ) : F.Carrier)
  rw [uniformizerUnit_zpow_value, neg_neg]

private theorem lattice_multiple (χ : Character) (hu : ∀ v : F.Carrierˣ, ‖(χ v : ℂ)‖ = 1)
    (hneg : ∃ v : F.Carrierˣ, (χ v : ℂ) = -1)
    (hπ : (χ (uniformizerUnit T) : ℂ) = 1 ∨ (χ (uniformizerUnit T) : ℂ) = -1)
    (ψ : AdditiveCharacter) (μ : SelfDualHaar T ψ) (j : ℕ) (hj : 1 ≤ j)
    (ha : T.multiplicativeConductor χ ≤ j) :
    letI := T.topology
    letI := borel F.Carrier
    ∃ r : ℝ, 0 < r ∧ (∫ x in (T.additiveLattice (T.additiveConductor ψ + j) : Set F.Carrier),
      gaussIntegrand T χ ψ.toAddChar 0 x ∂μ.val.measure) =
        (r : ℂ) * epsilon T χ ψ μ.val.measure 0 := by
  let := T.topology
  let := borel F.Carrier
  have hc := (conductorAt_iff T χ _).mpr rfl
  have hn := (additiveConductorAt_iff T ψ _).mpr rfl
  have hs := converges T χ hu
  unfold epsilon
  by_cases h0 : T.multiplicativeConductor χ = 0
  · rw [h0] at hc ⊢
    apply unramified_lattice T χ hc _ ψ hn μ.val hs j hj
    refine hπ.resolve_left fun h => ?_
    obtain ⟨v, hv⟩ := hneg
    rw [chi_eq_zpow_ord T χ hc (uniformizerUnit_ord T) v, h, one_zpow] at hv
    norm_num at hv
  · refine ⟨1, one_pos, ?_⟩
    rw [setIntegral_additiveLattice_gauss_ramified T _ (uniformizerUnit_ord T) χ hc h0 ψ hn μ.val
      hs j, ite_eq_left ha, Complex.ofReal_one, one_mul]

private theorem trivial_epsilon (χ : Character) (hχ : ∀ v : F.Carrierˣ, (χ v : ℂ) = 1)
    (ψ : AdditiveCharacter) (μ : SelfDualHaar T ψ) :
    langlandsEpsilonAtSelfDual T χ ψ μ (1 / 2) = 1 := by
  let := T.topology
  let := borel F.Carrier
  have hc : ConductorAt T χ 0 := ⟨fun v _ => Units.ext (hχ v), fun _ _ => Nat.zero_le _⟩
  obtain ⟨r, hr, he⟩ := positive_shift T χ ψ μ
  have hq := residueCardinality_pos' T
  have hμ := (haar_integer_units_masses T μ.val).1
  refine eq_of_positive_multiples (unit_norm T χ (fun x => by rw [hχ, norm_one]) ψ μ) norm_one
    hr (show 0 < (T.residueCardinality : ℝ) ^ (T.additiveConductor ψ) *
      (μ.val.measure (integerRing T)).toReal from mul_pos (zpow_pos hq _) hμ) ?_
  rw [← he, epsilon, ← (conductorAt_iff T χ 0).mp hc, epsilonAt_zero_eq, hχ, one_zpow,
    show spectralVariable T 0 = 1 by simp [spectralVariable], mul_one, one_mul, mul_one,
    Complex.ofReal_mul, Complex.ofReal_zpow]

end QuadraticEpsilon
open QuadraticEpsilon

theorem quadraticEpsilon : QuadraticEpsilonStatement := by
  intro p _ F T
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro ψ μ a χ hχ
  let := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  have hsign (v : F.Carrierˣ) : (χ v : ℂ) = 1 ∨ (χ v : ℂ) = -1 := by
    rw [hχ]
    rcases hilbertSymbol_eq_one_or a v with h | h <;> simp [h]
  have hu (v : F.Carrierˣ) : ‖(χ v : ℂ)‖ = 1 := by
    rcases hsign v with h | h <;> simp [h]
  by_cases ha : IsSquare (a : F.Carrier)
  · obtain ⟨x, hx⟩ := ha
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    have ha' : a = Units.mk0 x hx0 ^ 2 := Units.ext (by simp [sq, hx])
    have hc : ∀ v : F.Carrierˣ, (χ v : ℂ) = 1 := fun v => by
      rw [hχ, ha', hilbertSymbol_sq_left, Units.val_one, Int.cast_one]
    rw [trivial_epsilon T χ hc ψ μ, ha', ← one_mul (Units.mk0 x hx0 ^ 2),
      weilIndexOne_scale_mul_sq, UnitaryAdditiveCharacter.scale_one, div_self (weilIndexOne_ne_zero ψ)]
  have hneg : ∃ v : F.Carrierˣ, (χ v : ℂ) = -1 := by
    obtain ⟨v, hv⟩ := exists_hilbertSymbol_eq_neg_one ha
    exact ⟨v, by simp [hχ, hv]⟩
  let g := gaussIntegrand T χ ψ.toAddChar 0
  have hg : Measurable g := by
    unfold g
    rw [gaussIntegrand_zero]
    exact measurable_of_continuousOn_compl_singleton 0 (Quasicharacter.continuousOn_epsilonIntegrand χ ψ)
  have hg' (v : F.Carrierˣ) : g v = ((hilbertSymbol F.Carrier a v : ℤ) : ℂ) * ψ.complex v := by
    unfold g
    rw [gaussIntegrand_zero, Quasicharacter.epsilonIntegrand, Quasicharacter.extendZero_unit, ← hχ]
    rcases hsign v with h | h <;> simp [h]
  have := μ.val.isAddHaar
  obtain ⟨r, hr, s₀, hstable⟩ := quadraticGauss μ.val.measure ψ a ha g hg hg'
  let n := T.additiveConductor ψ
  let j := T.multiplicativeConductor χ + (-T.ord (s₀ : F.Carrier) - n).toNat + 1
  have hj : 1 ≤ j := by unfold j; omega
  have hj' : T.multiplicativeConductor χ ≤ j := by unfold j; omega
  have hs : (s₀ : F.Carrier) ∈ (T.additiveLattice (n + j) : Set F.Carrier) := by
    rw [SetLike.mem_coe, T.mem_additiveLattice, gauss_valuation_le_exp_iff T s₀.ne_zero]
    unfold j
    omega
  rw [lattice_eq_ball] at hs
  have he := hstable _ hs
  rw [← lattice_eq_ball] at he
  obtain ⟨u, hu', hlat⟩ := lattice_multiple T χ hu hneg (hsign _) ψ μ j hj hj'
  obtain ⟨v, hv, hshift⟩ := positive_shift T χ ψ μ
  refine eq_of_positive_multiples (unit_norm T χ hu ψ μ)
    (by rw [norm_div, norm_weilIndexOne, norm_weilIndexOne, div_one]) (mul_pos hu' hv) hr ?_
  rw [Complex.ofReal_mul, mul_assoc, ← hshift, ← hlat]
  exact he

end Langlands.LocalFactor.PadicAbelian
