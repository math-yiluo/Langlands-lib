import Langlands.LocalFactor.Abelian.ZetaShells
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The unramified rank-one integral in valuation shells -/

noncomputable section

open MeasureTheory Set
open scoped WithZero

set_option autoImplicit false

universe u

namespace Langlands.Unramified

open LocalFactor.PadicAbelian

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)

local notation "LocalHaar" =>
  @HarmonicAnalysis.AdditiveHaarMeasure F.Carrier _ T.topology (@borel F.Carrier T.topology)

/-- In the rank-one spherical integral the inside of the integer ring has
value one. Outside, the absolute value supplies the inverse modulus of the
diagonal factor and `z` supplies the unramified character ratio. -/
def rankOneSphericalKernel (z : ℂ) (x : F.Carrier) : ℂ := by
  classical
  exact if x ∈ integerRing T then 1
    else (T.normalizedAbs x : ℂ)⁻¹ * z ^ (-T.ord x).toNat

/-- A nonzero field element is integral exactly when its order is nonnegative. -/
theorem mem_integerRing_iff_nonneg_order {x : F.Carrier} (hx : x ≠ 0) :
    x ∈ integerRing T ↔ 0 ≤ T.ord x := by
  rw [integerRing_eq_lattice_zero]
  change T.discreteValuation x ≤ WithZero.exp (0 : ℤ) ↔ _
  rw [discreteValuation_eq_exp_neg_ord T hx, WithZero.exp_le_exp]
  omega

private def negativeOrderShell (n : ℕ) : Set F.Carrier :=
  orderShell T (-((n + 1 : ℕ) : ℤ))

private theorem iUnion_negativeOrderShell :
    (⋃ n, negativeOrderShell T n) = (integerRing T)ᶜ := by
  ext x
  simp only [mem_iUnion, mem_compl_iff]
  constructor
  · rintro ⟨n, hx, h⟩ hO
    have hpos := (mem_integerRing_iff_nonneg_order T hx).mp hO
    omega
  · intro hx
    have hx₀ : x ≠ 0 := by
      intro he
      subst x
      apply hx
      rw [integerRing_eq_lattice_zero]
      exact (T.additiveLattice 0).zero_mem
    have hk : T.ord x < 0 := lt_of_not_ge (fun h => hx ((mem_integerRing_iff_nonneg_order T hx₀).mpr h))
    have hcast : ((-T.ord x).toNat : ℤ) = -T.ord x := Int.toNat_of_nonneg (by omega)
    refine ⟨(-T.ord x).toNat - 1, hx₀, ?_⟩
    omega

/-- The valuation-shell integral gives the rank-one factor
`(1 - q⁻¹ z) / (1 - z)` for `‖z‖ < 1`. The measure factor is the volume
of the integer ring. -/
theorem integral_rankOneSphericalKernel (μ : LocalHaar)
    (ϖ : F.Carrierˣ) (hϖ : T.ord (ϖ : F.Carrier) = 1) {z : ℂ} (hz : ‖z‖ < 1) :
    letI := T.topology
    letI := borel F.Carrier
    Integrable (rankOneSphericalKernel T z) μ.measure ∧
      (∫ x, rankOneSphericalKernel T z x ∂μ.measure) =
        ((μ.measure (integerRing T)).toReal : ℂ) *
          ((1 - (T.residueCardinality : ℂ)⁻¹ * z) / (1 - z)) := by
  classical
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := borel F.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let q : ℝ := T.residueCardinality
  let d := μ.measure
  let O := integerRing T
  let U := integralUnits T
  let S := negativeOrderShell T
  let g := rankOneSphericalKernel T z
  have hq : 0 < q := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one T.residueCardinality_gt_one)
  have hO : MeasurableSet O := by
    change MeasurableSet (integerRing T)
    rw [integerRing_eq_lattice_zero]
    exact (T.isOpen_additiveLattice 0).measurableSet
  have hOm : d O ≠ ⊤ := by
    change d (integerRing T) ≠ ⊤
    rw [integerRing_eq]
    exact T.integerVolume_measure_ne_top μ
  have hS (n : ℕ) : IsCompact (S n) ∧ MeasurableSet (S n) := orderShell_compact_measurable T _
  have hSO (n : ℕ) {x : F.Carrier} (hx : x ∈ S n) : x ∉ O := by
    intro hxO
    have hpos := (mem_integerRing_iff_nonneg_order T hx.1).mp hxO
    have hn : T.ord x = -((n + 1 : ℕ) : ℤ) := hx.2
    omega
  have hVal (n : ℕ) : EqOn g (fun _ => (((q ^ (n + 1))⁻¹ : ℝ) : ℂ) * z ^ (n + 1)) (S n) := by
    intro x hx
    have hn : T.ord x = -((n + 1 : ℕ) : ℤ) := hx.2
    have hxO : x ∉ integerRing T := hSO n hx
    simp only [g, rankOneSphericalKernel, hxO, ↓reduceIte, T.normalizedAbs_of_ne_zero hx.1,
      hn, neg_neg, zpow_natCast, Int.toNat_natCast, Complex.ofReal_inv, q]
  have hV₀ : EqOn g (fun _ => (1 : ℂ)) O := by
    intro x hx
    change x ∈ integerRing T at hx
    simp [g, rankOneSphericalKernel, hx]
  have hMass (n : ℕ) : d.real (S n) = q ^ (n + 1) * d.real U := by
    simpa only [S, negativeOrderShell, U, q, d, integral_const, measureReal_restrict_apply_univ,
      smul_eq_mul, neg_neg,
      zpow_natCast, mul_one] using
      (setIntegral_orderShell T μ ϖ hϖ (-((n + 1 : ℕ) : ℤ)) (fun _ => (1 : ℝ)))
  have hIntO : IntegrableOn g O d :=
    (integrableOn_congr_fun hV₀ hO).mpr (integrableOn_const hOm)
  have hIntS (n : ℕ) : IntegrableOn g (S n) d :=
    (integrableOn_congr_fun (hVal n) (hS n).2).mpr
      (integrableOn_const (hS n).1.measure_ne_top)
  have hNorm (n : ℕ) : (∫ x in S n, ‖g x‖ ∂d) = d.real U * ‖z‖ ^ (n + 1) := by
    rw [setIntegral_congr_fun (hS n).2 (fun x hx => congrArg norm (hVal n hx)),
      integral_const, measureReal_restrict_apply_univ, smul_eq_mul, hMass, norm_mul,
      Complex.norm_real,
      Real.norm_of_nonneg (by positivity), norm_pow]
    field_simp [hq.ne']
  have hIntU : IntegrableOn g (⋃ n, S n) d := by
    apply integrableOn_iUnion_of_summable_integral_norm hIntS
    simp_rw [hNorm, pow_succ', ← mul_assoc]
    exact (summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left _
  have hDisj : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro i j hij
    apply pairwise_disjoint_orderShell T
    intro h
    exact hij (by omega)
  have hIntegralS (n : ℕ) : (∫ x in S n, g x ∂d) = (d.real U : ℂ) * z ^ (n + 1) := by
    rw [setIntegral_congr_fun (hS n).2 (hVal n), integral_const, measureReal_restrict_apply_univ,
      hMass]
    simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow]
    have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    field_simp [hq']
  have hCover : O ∪ (⋃ n, S n) = univ := by
    change O ∪ (⋃ n, negativeOrderShell T n) = univ
    rw [iUnion_negativeOrderShell, union_compl_self]
  have hOU : Disjoint O (⋃ n, S n) := by
    change Disjoint O (⋃ n, negativeOrderShell T n)
    rw [iUnion_negativeOrderShell]
    exact disjoint_compl_right
  have hz₁ : 1 - z ≠ 0 := by
    intro he
    have he' := sub_eq_zero.mp he
    rw [← he', norm_one] at hz
    exact (lt_irrefl _ hz)
  refine ⟨integrableOn_univ.mp (hCover ▸ hIntO.union hIntU), ?_⟩
  rw [← setIntegral_univ, ← hCover, setIntegral_union hOU (MeasurableSet.iUnion fun n => (hS n).2)
    hIntO hIntU, integral_iUnion (fun n => (hS n).2) hDisj hIntU,
    setIntegral_congr_fun hO hV₀, integral_const, measureReal_restrict_apply_univ]
  simp_rw [hIntegralS, pow_succ', ← mul_assoc (d.real U : ℂ), tsum_mul_left,
    tsum_geometric_of_norm_lt_one hz]
  have hMU : d.real U = (1 - q⁻¹) * d.real O := (haar_integer_units_masses T μ).2.2
  rw [hMU]
  simp only [Complex.real_smul, mul_one, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_one,
    Complex.ofReal_inv]
  change (d.real O : ℂ) + ((1 - (q : ℂ)⁻¹) * (d.real O : ℂ) * z) * (1 - z)⁻¹ =
    (d.real O : ℂ) * ((1 - (q : ℂ)⁻¹ * z) / (1 - z))
  field_simp [hz₁]
  ring

end Langlands.Unramified
