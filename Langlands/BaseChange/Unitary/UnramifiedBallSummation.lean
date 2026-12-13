import Langlands.BaseChange.Unitary.UnramifiedRootModuli
import Langlands.BaseChange.Unitary.UnramifiedRadicalDecomposition
import Langlands.BaseChange.Unitary.PrincipalSeriesStepRetraction
import Langlands.BaseChange.Unitary.UnramifiedSimpleRootBalls
import Langlands.BaseChange.Unitary.UnramifiedPolynomialIntertwining
import Langlands.BaseChange.Unitary.PrincipalSeriesIntertwiningCovariance
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Langlands.BaseChange.Unitary.PrincipalSeries

namespace BallSummation

private theorem sub_ne {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h, norm_one] at hz
  exact lt_irrefl _ hz

/-- Sum over nested balls of volumes `Q^m b^(2⌊m/2⌋)`. The case `b = 1` is allowed. -/
theorem integral {X : Type*} [MeasurableSpace X] (μ : Measure X) (d : X → ℕ)
    {Q b : ℕ} (hQ : 1 ≤ Q) (hb : 1 ≤ b)
    (hvol : ∀ m : ℕ, MeasurableSet {x | d x ≤ m} ∧
      μ {x | d x ≤ m} = (Q : ℝ≥0∞) ^ m * ((b ^ 2 : ℕ) : ℝ≥0∞) ^ (m / 2))
    {z : ℂ} (hz : ‖z‖ < 1) (F : X → ℂ)
    (hF : ∀ x, F x = ((Q : ℂ)⁻¹ * (b : ℂ)⁻¹ * z) ^ d x) :
    Integrable F μ ∧ ∫ x, F x ∂μ =
      (1 - (Q : ℂ)⁻¹ * (b : ℂ)⁻¹ * z) * (1 + (b : ℂ)⁻¹ * z) / (1 - z ^ 2) := by
  classical
  have hQr : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hbr : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hQc : (Q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hbc : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let w := (Q : ℂ)⁻¹ * (b : ℂ)⁻¹ * z
  have hwz : (Q : ℂ) * b * w = z := by unfold w; field_simp
  have hw : ‖w‖ < 1 := by
    have h := congrArg norm hwz
    simp only [norm_mul, Complex.norm_natCast] at h
    exact lt_of_le_of_lt (le_mul_of_one_le_left (norm_nonneg w) (one_le_mul_of_one_le_of_one_le
      hQr hbr)) (h.trans_lt hz)
  have hz2 : ‖z ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (by decide)
  have hplus : 1 + (b : ℂ)⁻¹ * z ≠ 0 := by
    rw [← sub_neg_eq_add]
    apply sub_ne
    rw [norm_neg, norm_mul, norm_inv, Complex.norm_natCast]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hbr)) hz
  let S := fun m : ℕ => {x | d x ≤ m}
  let f : ℕ → X → ℂ := fun m => (S m).indicator fun _ => w ^ m * (1 - w)
  have hpt (x : X) : F x = ∑' m, f m x := by
    rw [hF]
    symm
    apply HasSum.tsum_eq
    rw [← hasSum_nat_add_iff' (d x)]
    have h0 : ∑ i ∈ Finset.range (d x), f i x = 0 :=
      Finset.sum_eq_zero fun i hi => Set.indicator_of_notMem
        (show x ∉ S i from not_le.mpr (Finset.mem_range.mp hi)) _
    rw [h0, sub_zero]
    have he (m : ℕ) : f (m + d x) x = (w ^ d x * (1 - w)) * w ^ m := by
      unfold f
      rw [Set.indicator_of_mem (show x ∈ S (m + d x) from Nat.le_add_left _ _)]
      ring
    simp_rw [he]
    convert (hasSum_geometric_of_norm_lt_one hw).mul_left (w ^ d x * (1 - w)) using 1
    rw [mul_assoc (w ^ d x), mul_inv_cancel₀ (sub_ne hw), mul_one]
  have hint (m : ℕ) : Integrable (f m) μ := by
    apply (integrable_indicator_iff (hvol m).1).mpr
    refine integrableOn_const ?_
    rw [(hvol m).2]
    finiteness
  have hv (m : ℕ) : ∫ x, f m x ∂μ =
      (Q : ℂ) ^ m * (b : ℂ) ^ (2 * (m / 2)) * (w ^ m * (1 - w)) := by
    unfold f S
    rw [integral_indicator_const _ (hvol m).1, measureReal_def, (hvol m).2, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
      Complex.real_smul, pow_mul]
    push_cast
    rfl
  have he (j : ℕ) : ∫ x, f (2 * j) x ∂μ = (1 - w) * (z ^ 2) ^ j := by
    rw [hv, show 2 * j / 2 = j by omega, ← hwz]
    ring
  have ho (j : ℕ) : ∫ x, f (2 * j + 1) x ∂μ = (1 - w) * ((b : ℂ)⁻¹ * z) * (z ^ 2) ^ j := by
    rw [hv, show (2 * j + 1) / 2 = j by omega, ← hwz]
    field_simp
    ring
  have hg := hasSum_geometric_of_norm_lt_one hz2
  have hsum : HasSum (fun m => ∫ x, f m x ∂μ)
      ((1 - w) * (1 - z ^ 2)⁻¹ + (1 - w) * ((b : ℂ)⁻¹ * z) * (1 - z ^ 2)⁻¹) := by
    refine HasSum.even_add_odd ?_ ?_
    · simp_rw [he]; exact hg.mul_left _
    · simp_rw [ho]; exact hg.mul_left _
  have hnorm : Summable fun m => ∫ x, ‖f m x‖ ∂μ := by
    refine hsum.summable.norm.congr fun m => ?_
    unfold f S
    simp_rw [norm_indicator_eq_indicator_norm]
    rw [integral_indicator_const _ (hvol m).1, integral_indicator_const _ (hvol m).1,
      norm_smul, Real.norm_of_nonneg measureReal_nonneg, smul_eq_mul]
  have hi : ∫ x, F x ∂μ = (1 - w) * (1 + (b : ℂ)⁻¹ * z) / (1 - z ^ 2) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      ← integral_tsum_of_summable_integral_norm hint hnorm, hsum.tsum_eq, div_eq_mul_inv]
    ring
  refine ⟨Integrable.of_integral_ne_zero ?_, hi⟩
  rw [hi]
  exact div_ne_zero (mul_ne_zero (sub_ne hw) hplus) (sub_ne hz2)

universe u
open BorelData
attribute [local instance] subgroupMeasurableSpace

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] {G : Type u} [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  [NonarchimedeanGroup G] [LocallyCompactSpace G]
  {M : RationalBorelModel k B} {D : RationalRootModel M R}

private theorem char_pow (χ : B.UnramifiedCharacter) (m : B.borel.M)
    (τ : T.Lattice) (d : ℕ) (hm : T.valuation m = Multiplicative.ofAdd (d • τ)) :
    sphericalCharacter χ m = (sphericalCharacter χ (T.atUniformizer τ)) ^ d := by
  have h : m * ((T.atUniformizer τ)^d)⁻¹ ∈ T.valuation.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, map_pow, TorusCoordinates.atUniformizer,
      T.valuation_uniformizer, hm, ofAdd_nsmul, mul_inv_cancel]
  rw [T.ker_valuation] at h
  have hc := sphericalCharacter_eq_one χ (m := m * ((T.atUniformizer τ)^d)⁻¹) h
  rw [map_mul, map_inv, map_pow, mul_inv_eq_one] at hc
  exact hc

private def halfBase (q : ℕ) : RankOneKind → ℕ
  | .reduced _ => 1
  | .multipliable f => q ^ f

private theorem root_constants (q : ℕ) (hq : 1 < q) (r : RankOneKind) :
    1 ≤ r.qRoot q ∧ 1 ≤ halfBase q r ∧ r.qHalf q = (halfBase q r)^2 ∧
      (q : ℂ) ^ r.weightedMultiplicity = (r.qRoot q : ℂ) * halfBase q r := by
  have h : 0 < q := by omega
  cases r with
  | reduced f =>
    simp [RankOneKind.qRoot, RankOneKind.residueDegree, RankOneKind.qHalf,
      RankOneKind.weightedMultiplicity, halfBase, Nat.one_le_iff_ne_zero, h.ne']
  | multipliable f =>
    simp [RankOneKind.qRoot, RankOneKind.residueDegree, RankOneKind.qHalf,
      RankOneKind.weightedMultiplicity, halfBase, Nat.one_le_iff_ne_zero, h.ne',
      two_mul, pow_add, pow_two]

omit [NonarchimedeanGroup G] [LocallyCompactSpace G] in
private theorem scalar_eq (i : Fin R.count) {z : ℂ} (hz : ‖z‖ < 1) :
    (1 - ((R.kind i).qRoot T.q : ℂ)⁻¹ * (halfBase T.q (R.kind i) : ℂ)⁻¹ * z) *
      (1 + (halfBase T.q (R.kind i) : ℂ)⁻¹ * z) / (1 - z ^ 2) =
      R.factorNum i z / R.factorDen i z := by
  unfold RootData.factorNum RootData.factorDen
  dsimp only
  cases h : R.kind i with
  | reduced f =>
    have hp : 1 + z ≠ 0 := by
      rw [← sub_neg_eq_add]; exact sub_ne (by rwa [norm_neg])
    simp only [halfBase, Nat.cast_one, inv_one, mul_one, one_mul]
    rw [show 1 - z ^ 2 = (1 - z) * (1 + z) by ring, mul_div_mul_right _ _ hp]
  | multipliable f =>
    have hh := (root_constants T.q T.one_lt_q (.multipliable f)).2.2.1
    rw [hh, Nat.cast_pow, Real.sqrt_sq (by positivity)]
    simp

/-- The simple spherical integral at the identity, with the cancelled denominator. -/
theorem at_one (hB : B.IsIwasawa) (hb : UnramifiedSimpleRootBalls R M D)
    (hm : UnramifiedRootModuli R M D) {i : Fin R.count} (hi : i ∈ R.simple)
    (s : B.WeylRepresentative) (hs : s.classOf = R.reflection i)
    (χ : B.UnramifiedCharacter) (hz : ‖R.z χ i‖ < 1) :
    Integrable (hB.sphericalIntegrand s χ 1) (radicalHaar s) ∧
      ∫ x, hB.sphericalIntegrand s χ 1 x ∂(radicalHaar s) =
        R.factorNum i (R.z χ i) / R.factorDen i (R.z χ i) := by
  obtain ⟨d, hd, hv⟩ := hb i hi s hs
  obtain ⟨_, hδ⟩ := hm.2
  obtain ⟨hQ, hbase, hh, he⟩ := root_constants T.q T.one_lt_q (R.kind i)
  simp only [hh] at hv
  rw [← scalar_eq i hz]
  refine integral (radicalHaar s) d hQ hbase hv hz _ ?_
  intro x
  obtain ⟨p, κ, hx, ht⟩ := hd x
  rw [IsIwasawa.sphericalIntegrand, mul_one, hx,
    hB.iwasawaFunction_eq _ (fun _ hk => sphericalCharacter_eq_one χ hk) p κ.2,
    char_pow χ _ _ _ ht, Units.val_pow_eq_pow_val, sphericalCharacter, MonoidHom.mul_apply,
    Units.val_mul, (hδ i hi s hs).1, he, mul_inv]
  rfl

/-- The kernel of the wall projection is normal in the positive radical, and its
product with the image covers that radical. -/
theorem complement (hr : UnramifiedRadicalDecomposition R M D) {i : Fin R.count}
    (hi : i ∈ R.simple) (s : B.WeylRepresentative) (hs : s.classOf = R.reflection i) :
    (∀ u ∈ B.borel.U, ∃ v ∈ B.stepComplement s, ∃ c ∈ B.intertwiningRadical s, u = v * c) ∧
    (∀ x ∈ B.intertwiningRadical s, ∀ v ∈ B.stepComplement s,
      (s.element : G)⁻¹ * (x * v * x⁻¹) * s.element ∈ B.borel.U) := by
  obtain ⟨ρ, _, hid, hker, _⟩ := (hr.2 i hi s hs).1
  constructor
  · intro u hu
    let a : B.borel.U := ⟨u, hu⟩
    let c : B.borel.U := ⟨ρ a, (ρ a).property.1⟩
    have hc : ρ c = ρ a := Subtype.ext (hid (ρ a))
    refine ⟨↑(a * c⁻¹), (mem_stepComplement s _).mpr ⟨(a * c⁻¹).property,
      (hker _).mp ?_⟩, ρ a, (ρ a).property, ?_⟩
    · rw [map_mul, map_inv, hc, mul_inv_cancel]
    · change u = u * ((ρ a : G)⁻¹) * (ρ a : G)
      rw [inv_mul_cancel_right]
  · intro x hx v hv
    rw [mem_stepComplement] at hv
    let a : B.borel.U := ⟨x, hx.1⟩
    let b : B.borel.U := ⟨v, hv.1⟩
    have h : ρ b = 1 := (hker b).mpr hv.2
    apply (hker (a * b * a⁻¹)).mp
    rw [map_mul, map_mul, map_inv, h, mul_one, mul_inv_cancel]

/-- Spherical evaluation everywhere in the convergence region of a simple reflection. -/
theorem spherical (hB : B.IsIwasawa) (hb : UnramifiedSimpleRootBalls R M D)
    (hm : UnramifiedRootModuli R M D) (hr : UnramifiedRadicalDecomposition R M D)
    {i : Fin R.count} (hi : i ∈ R.simple) (s : B.WeylRepresentative)
    (hs : s.classOf = R.reflection i) (χ : B.UnramifiedCharacter) (hz : ‖R.z χ i‖ < 1) :
    hB.HasSphericalIntegral s χ (R.factorNum i (R.z χ i) / R.factorDen i (R.z χ i)) := by
  obtain ⟨h1, hv⟩ := at_one hB hb hm hi s hs χ hz
  obtain ⟨hMop, hδ⟩ := hm.2
  obtain ⟨hdec, hconj⟩ := complement hr hi s hs
  rw [← hv]
  exact hB.hasSphericalIntegral_of_covariant hMop s χ (hδ i hi s hs).2 _ hdec hconj (hm.1 s) h1

end BallSummation

end Langlands.BaseChange.Unitary.PrincipalSeries
