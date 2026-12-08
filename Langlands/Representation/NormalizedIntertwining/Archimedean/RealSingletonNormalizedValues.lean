import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingletonNormalizedScalar
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingletonNormalizedSwap
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealAngleTransform
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedStrictTransfer
import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentRealizationReductionProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviLanding
import Langlands.Representation.Archimedean.RealLanglandsQuotientUniqueProof

/-! # Compact rotation coefficients of real singleton swaps -/

open scoped Topology Matrix.Norms.Operator

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.HarmonicAnalysis
  Langlands.LocalFactor.Archimedean Langlands.Analysis.SeveralComplex BlockShape MeasureTheory Set
open RealBlockRotation RealBlockFourierFinite RealBlockMultiplier RealRankOneFourier
open RealCharacterPair
open Langlands.Global.RankinSelbergGlobal.ArchimedeanLocal (realSelfDualMeasure)
open Langlands.Global.RankinSelbergGlobal.RealRankZero (realPairLFactor_character)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace RealSingletonFourier

variable {n : ℕ} {i j : Fin n} {π : Blocks ℝ (singletons n)}

/-- The restriction of a section to a left rotation of a fixed compact element. -/
def orbit (p : ℕ) (f : Langlands.GeneralLinear n ℝ → ℂ) (k : unitaryCompact ℝ n) : ℝ → ℂ :=
  fun θ => f (blockRotation n p θ * k.val)

private theorem orbit_trigPoly (hp : i.val + 1 < n) {s : Fin n → ℂ}
    (f : inducedKFinite π s) (k : unitaryCompact ℝ n) : ∃ D, orbit i.val f.val k ∈ trigPoly D := by
  obtain ⟨D, hD⟩ := exists_trigPoly_of_mem_kFiniteVectors hp f.2.1.1.continuous f.2.2
  exact ⟨D, hD k.val k.property⟩

private theorem blockRotation_pi_eq_adjacentDiagonal (hij : j.val = i.val + 1) :
    blockRotation n i Real.pi = Iwasawa.diagonalUnits (adjacentDiagonal ℝ i j (-1) (-1)) := by
  have hp : (i : ℕ) + 1 < n := hij ▸ j.isLt
  have hi : RealBlockRotation.ia hp = i := Fin.ext rfl
  have hj : RealBlockRotation.ib hp = j := Fin.ext hij.symm
  have hne : i ≠ j := by omega
  rw [blockRotation_pi hp, hi, hj]
  apply Units.ext
  rw [Units.val_mul, Unitary.val_toUnits_apply, Unitary.val_toUnits_apply,
    signReflection_val, signReflection_val, Matrix.diagonal_mul_diagonal,
    Iwasawa.diagonalUnits_val]
  congr 1
  funext k
  by_cases hki : k = i <;> by_cases hkj : k = j <;>
    simp [adjacentDiagonal, hki, hkj, hne, hne.symm]

private theorem orbit_parity (hij : j.val = i.val + 1) (d : Fin n → RealCharacterData)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (realSingletonChar d a g : ℂ) * v.val 1)
    {s : Fin n → ℂ} (f : inducedKFinite π s) (k : unitaryCompact ℝ n) (θ : ℝ) :
    orbit i.val f.val k (θ + Real.pi) =
      (-1 : ℂ) ^ ((d i).parity + (d j).parity).val * orbit i.val f.val k θ := by
  change f.val (blockRotation n i (θ + Real.pi) * k.val) = _
  rw [add_comm θ Real.pi, blockRotation_add, blockRotation_pi_eq_adjacentDiagonal hij, mul_assoc,
    inducedKFinite_apply_diagonalUnits (realSingletonChar d) hχ,
    real_adjacentDiagonal_neg_character d s (by omega)]
  rfl

private theorem coeff_eq_zero_of_mismatched_parity {F : ℝ → ℂ} {ε : ℕ}
    (hε : ε < 2) (hF : ∀ θ, F (θ + Real.pi) = (-1 : ℂ) ^ ε * F θ)
    {l : ℤ} (hl : ¬ Even (l - (ε : ℤ))) : coeff l F = 0 := by
  have hj : l.natAbs % 2 ≠ ε := by
    rw [Int.even_iff] at hl
    omega
  have hperiod : Function.Periodic F (2 * Real.pi) := by
    intro θ
    rw [show θ + 2 * Real.pi = (θ + Real.pi) + Real.pi by ring, hF, hF,
      ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨ε, rfl⟩, one_mul]
  have hshift : (fun θ => F (θ + Real.pi)) = (-1 : ℂ) ^ ε • F := funext hF
  have he := coeff_comp_add hperiod l Real.pi
  have hmode : expMode l Real.pi = (-1 : ℂ) ^ l := by
    rw [expMode, mul_assoc, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  rw [hshift, coeff_smul, hmode] at he
  by_contra hn
  have hsign := mul_right_cancel₀ hn he
  simp only [neg_one_pow_eq_ite, neg_one_zpow_eq_ite, ← Int.natAbs_even, Nat.even_iff,
    Nat.mod_eq_of_lt hε] at hsign
  have hcases : ε = 0 ∨ ε = 1 := by omega
  rcases hcases with hzero | hone
  · have hjone : l.natAbs % 2 = 1 := by omega
    norm_num [hzero, hjone] at hsign
  · have hjzero : l.natAbs % 2 = 0 := by omega
    norm_num [hone, hjzero] at hsign

/-- On its convergence region the real singleton integral acts on each compact
rotation orbit by the angle transform times the additive Haar scale. -/
theorem adjacentIntegral_orbit (hij : j.val = i.val + 1) (μ : AdditiveHaarMeasure ℝ)
    (d : Fin n → RealCharacterData)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (realSingletonChar d a g : ℂ) * v.val 1)
    {s : Fin n → ℂ} {u : ℂ} (hu₀ : u = s i - s j + (d i).exponent - (d j).exponent)
    (hu : 0 < u.re) {A} (hA : IsIntertwiningIntegral μ (Equiv.swap i j) π s A)
    (f : inducedKFinite π s) (k : unitaryCompact ℝ n) :
    orbit i.val (A.val f).val k =
      (Measure.addHaarScalarFactor μ.measure (volume : Measure ℝ) : ℂ) •
        angleTransform u (orbit i.val f.val k) := by
  have hp : i.val + 1 < n := hij ▸ j.isLt
  obtain ⟨D, hF⟩ := orbit_trigPoly hp f k
  funext t
  let g := blockRotation n i t * k.val
  have hshift (θ : ℝ) : f.val (blockRotation n i θ * g) = orbit i.val f.val k (θ + t) := by
    change f.val (blockRotation n i θ * (blockRotation n i t * k.val)) = _
    rw [← mul_assoc, ← blockRotation_add]
    rfl
  have hW : IntegrableOn (fun θ : ℝ => (Real.sin θ : ℂ) ^ (u - 1) *
      f.val (blockRotation n i θ * g)) (Ioo 0 Real.pi) := by
    simpa only [hshift] using (angleTransform_trigPoly hu hF).1 t
  have hchart (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) :
      f.val (adjacentSignedChart ℝ i j (by omega) (RealSwapLandingRankOne.cotan θ) * g) =
        (Real.sin θ : ℂ) ^ (u + 1) * f.val (blockRotation n i θ * g) := by
    rw [hu₀]
    exact eval_adjacentSignedChart_real d hχ hij f g (RealSwapLandingRankOne.sin_pos_of_mem_Ioo hθ)
  obtain ⟨_, hangle⟩ := real_adjacentSwapIntegral_eq_angleIntegral hij μ f.val g u hchart hW
  have hFint := (hA f g).2
  change (∫ x, adjacentSwapIntegrand ℝ i j f.val g x ∂(Measure.pi fun _ => μ.measure)) =
    (A.val f).val g at hFint
  change (A.val f).val g =
    (Measure.addHaarScalarFactor μ.measure (volume : Measure ℝ) : ℂ) * angleTransform u (orbit i.val f.val k) t
  rw [← hFint, hangle]
  simp only [hshift, angleTransform]

private def multiplierDenominator (ε : ℤ) (D : ℕ) (u : ℂ) : ℂ :=
  ∏ l ∈ Finset.range D, ((ε : ℂ) + 2 * l + 1 + u)

private def clearedMultiplier (ε : ℤ) (D : ℕ) (l : ℤ) (u : ℂ) : ℂ :=
  (if 0 ≤ l then 1 else (-1 : ℂ) ^ ε.natAbs) *
    (∏ q ∈ Finset.range (l.natAbs / 2), ((ε : ℂ) + 2 * q + 1 - u)) *
    ∏ q ∈ Finset.range D \ Finset.range (l.natAbs / 2), ((ε : ℂ) + 2 * q + 1 + u)

private theorem multiplierDenominator_mul_genericMultiplier (ε : ℤ) {D : ℕ} {l : ℤ}
    (hl : l.natAbs / 2 ≤ D) {u : ℂ} (hu : ∀ q < D, (ε : ℂ) + 2 * q + 1 + u ≠ 0) :
    multiplierDenominator ε D u * genericMultiplier u ε l = clearedMultiplier ε D l u := by
  let m := l.natAbs / 2
  let b (q : ℕ) := (ε : ℂ) + 2 * q + 1 + u
  have hsub : Finset.range m ⊆ Finset.range D := Finset.range_mono hl
  have hne : (∏ q ∈ Finset.range m, b q) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => hu q (Finset.mem_range.mp (hsub hq))
  have hext : genericMultiplier u ε l =
      (if 0 ≤ l then 1 else (-1 : ℂ) ^ ε.natAbs) * genericSeq u ε m := by
    by_cases h : 0 ≤ l <;> simp [genericMultiplier, RealBlockMultiplier.extend, h, m]
  rw [hext, genericSeq, Finset.prod_div_distrib]
  change (∏ q ∈ Finset.range D, b q) * _ = _
  rw [← Finset.prod_sdiff (f := b) hsub]
  unfold clearedMultiplier
  change (_ * ∏ q ∈ Finset.range m, b q) *
    (_ * ((∏ q ∈ Finset.range m, ((ε : ℂ) + 2 * q + 1 - u)) / ∏ q ∈ Finset.range m, b q)) =
    _ * _ * ∏ q ∈ Finset.range D \ Finset.range m, b q
  field_simp [hne]
  ring

private theorem multiplierDenominator_ne_zero (ε : ℤ) {D : ℕ} {u : ℂ}
    (hu : ∀ q < D, (ε : ℂ) + 2 * q + 1 + u ≠ 0) : multiplierDenominator ε D u ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun q hq => hu q (Finset.mem_range.mp hq)

private theorem differentiable_multiplierDenominator (ε : ℤ) (D : ℕ) :
    Differentiable ℂ (multiplierDenominator ε D) := by
  unfold multiplierDenominator
  exact Differentiable.fun_finsetProd fun q _ => differentiable_id.const_add _

private theorem differentiable_clearedMultiplier (ε : ℤ) (D : ℕ) (l : ℤ) :
    Differentiable ℂ (clearedMultiplier ε D l) := by
  unfold clearedMultiplier
  exact ((Differentiable.fun_finsetProd fun q _ => differentiable_id.const_sub _).const_mul _).mul
    (Differentiable.fun_finsetProd fun q _ => differentiable_id.const_add _)

private def fourierMultiplier (D : ℕ) (m : ℤ → ℂ) (F : ℝ → ℂ) (θ : ℝ) : ℂ :=
  (2 * (Real.pi : ℂ))⁻¹ *
    ∑ l ∈ Finset.Icc (-(D : ℤ)) D, (m l * coeff l F) * expMode l θ

private theorem coeff_sum {ι : Type} (I : Finset ι) (V : ι → ℝ → ℂ)
    (hV : ∀ l ∈ I, Continuous (V l)) (j : ℤ) :
    coeff j (∑ l ∈ I, V l) = ∑ l ∈ I, coeff j (V l) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [coeff_zero_fun]
  | insert l I hl ih =>
    rw [Finset.sum_insert hl, Finset.sum_insert hl, coeff_add, ih]
    · exact fun q hq => hV q (Finset.mem_insert_of_mem hq)
    · exact hV l (Finset.mem_insert_self _ _)
    · have hsum : (∑ q ∈ I, V q) = fun t => ∑ q ∈ I, V q t := by
        funext t
        simp only [Finset.sum_apply]
      rw [hsum]
      exact continuous_finsetSum _ (fun q hq => hV q (Finset.mem_insert_of_mem hq))

private theorem coeff_fourierMultiplier {D : ℕ} {F : ℝ → ℂ} (hF : F ∈ trigPoly D)
    (m : ℤ → ℂ) (j : ℤ) : coeff j (fourierMultiplier D m F) = m j * coeff j F := by
  let I := Finset.Icc (-(D : ℤ)) D
  have hπ : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hFmul : fourierMultiplier D m F =
      (2 * (Real.pi : ℂ))⁻¹ • ∑ l ∈ I, (m l * coeff l F) • expMode l := by
    funext θ
    simp only [fourierMultiplier, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, I]
  rw [hFmul, coeff_smul, coeff_sum]
  · simp_rw [coeff_smul, coeff_expMode, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq']
    by_cases hj : j ∈ I
    · simp only [hj, ↓reduceIte]
      rw [mul_comm (m j * coeff j F), ← mul_assoc, inv_mul_cancel₀ hπ, one_mul]
    · have hJ : (D : ℤ) < |j| := lt_of_not_ge fun h => hj (Finset.mem_Icc.mpr (abs_le.mp h))
      simp [hj, coeff_eq_zero_of_mem_trigPoly hF hJ]
  · intro l hl
    exact (continuous_of_mem_trigPoly (expMode_mem_trigPoly (abs_le.mpr (Finset.mem_Icc.mp hl)))).const_smul _

private theorem angleTransform_eq_fourierMultiplier {u : ℂ} (hu : 0 < u.re)
    {ε D : ℕ} (hε : ε < 2) {F : ℝ → ℂ} (hF : F ∈ trigPoly D)
    (hpar : ∀ θ, F (θ + Real.pi) = (-1 : ℂ) ^ ε * F θ) :
    angleTransform u F =
      (Complex.I ^ ε * (Complex.Gammaℝ (u + (ε : ℂ)) / Complex.Gammaℝ (u + (ε : ℂ) + 1))) •
        fourierMultiplier D (genericMultiplier u ε) F := by
  let c := Complex.I ^ ε * (Complex.Gammaℝ (u + (ε : ℂ)) / Complex.Gammaℝ (u + (ε : ℂ) + 1))
  have he (l : ℤ) : coeff l (angleTransform u F) =
      c * (genericMultiplier u (ε : ℤ) l * coeff l F) := by
    by_cases hl : Even (l - (ε : ℤ))
    · exact coeff_angleTransform_eq_genericMultiplier hu hF hε hl
    · rw [(angleTransform_trigPoly hu hF).2.2, coeff_eq_zero_of_mismatched_parity hε hpar hl]
      simp
  funext θ
  rw [eq_sum_coeff_of_mem_trigPoly (angleTransform_trigPoly hu hF).2.1]
  simp_rw [he]
  change _ = c * ((2 * (Real.pi : ℂ))⁻¹ * ∑ l ∈ Finset.Icc (-(D : ℤ)) D,
    (genericMultiplier u (ε : ℤ) l * coeff l F) * expMode l θ)
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  exact mul_left_comm (2 * (Real.pi : ℂ))⁻¹ c _

/-- The effective exponent difference in the real singleton integral. -/
def difference (d : Fin n → RealCharacterData) (i j : Fin n) (s : Fin n → ℂ) : ℂ :=
  s i - s j + (d i).exponent - (d j).exponent

private theorem num_eval_of_regular {B' : BlockShape n} {π' : Blocks ℝ B'}
    {θ : (Fin n → ℂ) → Fin B'.length → ℂ}
    (P : MeromorphicFamily π π' id θ) {s : Fin n → ℂ} (hs : P.IsRegularAt s)
    (f : inducedKFinite π s) (g : Langlands.GeneralLinear n ℝ) :
    ((P.num s).val f).val g = P.den s * ((P.value s).val f).val g := by
  have h : P.den s • P.value s = P.num s := smul_inv_smul₀ hs _
  exact (congrArg (fun T : InducedMap π s π' (θ s) => (T.val f).val g) h).symm

private theorem num_apply_compact {B' : BlockShape n} {π' : Blocks ℝ B'}
    {θ : (Fin n → ℂ) → Fin B'.length → ℂ}
    (P : MeromorphicFamily π π' id θ) (s : Fin n → ℂ)
    (f : inducedKFinite π s) (k : unitaryCompact ℝ n) :
    ((P.num s).val f).val k.val = P.chartNumerator s (compactRestriction f) k 1 := by
  have h := P.chart s f
  exact (apply_eq_compactRestriction_one ((P.num s).val f) k).trans (congrFun (congrFun h k) 1)

private theorem normFactors (hij : j.val = i.val + 1) (a : ℝˣ)
    (d : Fin n → RealCharacterData) (s : Fin n → ℂ) :
    let ds : Fin n → List realParameterSystem.Param := fun l => [.character (d l)]
    let ε := ((d i).parity + (d j).parity).val
    let u := difference d i j s
    normalizingNumerator realParameterSystem (Equiv.swap i j) ds s =
        (Complex.Gammaℝ (u + (ε : ℂ) + 1))⁻¹ ∧
      normalizingDenominator realParameterSystem (Equiv.swap i j) ds a s =
        (Complex.Gammaℝ (u + (ε : ℂ)))⁻¹ *
          (realParameterSystem.pairEpsilon [.character (d i)] [.character (d j).inverse]
            a (s i - s j) : ℂ) := by
  dsimp only
  have hinv := permutationInversions_adjacentSwap hij.symm
  constructor
  · rw [normalizingNumerator, hinv, Finset.prod_singleton]
    change (realPairLFactor [.character (d i)] [.character (d j).inverse]).denominator
      (1 + s i - s j) = _
    rw [realPairLFactor_character]
    congr 2
    change 1 + s i - s j +
        ((d i).exponent + -(d j).exponent + (((d i).parity + (d j).parity).val : ℂ)) =
      difference d i j s + (((d i).parity + (d j).parity).val : ℂ) + 1
    unfold difference
    ring
  · rw [normalizingDenominator, hinv, Finset.prod_singleton]
    change (realPairLFactor [.character (d i)] [.character (d j).inverse]).denominator (s i - s j) *
      (realParameterSystem.pairEpsilon [.character (d i)] [.character (d j).inverse]
        a (s i - s j) : ℂ) = _
    rw [realPairLFactor_character]
    congr 3
    change s i - s j +
        ((d i).exponent + -(d j).exponent + (((d i).parity + (d j).parity).val : ℂ)) =
      difference d i j s + (((d i).parity + (d j).parity).val : ℂ)
    unfold difference
    ring

private theorem parity_eq_natAbs (c d : RealCharacterData) :
    (c.parity + d.parity).val = (pairParity d c).natAbs := by
  change (c.parity.val + d.parity.val) % 2 =
    (((d.parity.val + c.parity.val) % 2 : ℕ) : ℤ).natAbs
  rw [Int.natAbs_natCast, Nat.add_comm]

set_option maxHeartbeats 1600000 in
private theorem normalized_num_orbit_on_convergence (hij : j.val = i.val + 1) (a : ℝˣ)
    (d : Fin n → RealCharacterData)
    (hχ : ∀ l (v : (π l).KFinite) g, v.val g = (realSingletonChar d l g : ℂ) * v.val 1)
    (P U : MeromorphicFamily (B := singletons n) (B' := permutedShape (singletons n) (Equiv.swap i j))
      π (permutedBlocks (B := singletons n) (Equiv.swap i j) π) id
      (permutedParameter (B := singletons n) (Equiv.swap i j)))
    (s : Fin n → ℂ) (hUs : U.IsRegularAt s)
    (hI : IsIntertwiningIntegral (B := singletons n) (realSelfDualMeasure a)
      (Equiv.swap i j) π s (U.value s))
    (hPU : let ds : Fin n → List realParameterSystem.Param := fun l => [.character (d l)]
      (normalizingNumerator realParameterSystem (Equiv.swap i j) ds s * U.den s) • P.num s =
        (P.den s * normalizingDenominator realParameterSystem (Equiv.swap i j) ds a s) • U.num s)
    (hpos : 0 < (difference d i j s).re) (f : inducedKFinite π s) (k : unitaryCompact ℝ n)
    {D : ℕ} (hF : orbit i.val f.val k ∈ trigPoly D) :
    orbit i.val ((P.num s).val f).val k =
      (P.den s * realNormalizedCharacterSwapScalar a (d i) (d j) (s i - s j)) •
        fourierMultiplier D (genericMultiplier (difference d i j s)
          (((d i).parity + (d j).parity).val : ℤ)) (orbit i.val f.val k) := by
  let u := difference d i j s
  let ε := ((d i).parity + (d j).parity).val
  let μ := realSelfDualMeasure a
  let F := orbit i.val f.val k
  have hε : ε < 2 := ((d i).parity + (d j).parity).isLt
  have hreal₀ : 0 < (u + (ε : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    exact add_pos_of_pos_of_nonneg hpos (Nat.cast_nonneg _)
  have hreal₁ : 0 < (u + (ε : ℂ) + 1).re := by
    simp only [Complex.add_re, Complex.one_re] at *
    linarith
  have hΓ₀ := Complex.Gammaℝ_ne_zero_of_re_pos hreal₀
  have hΓ₁ := Complex.Gammaℝ_ne_zero_of_re_pos hreal₁
  have hs := normFactors hij a d s
  have hangle := angleTransform_eq_fourierMultiplier hpos hε hF (orbit_parity hij d hχ f k)
  have hU := adjacentIntegral_orbit hij μ d hχ (hu₀ := rfl) hpos hI f k
  funext t
  let g := blockRotation n i t * k.val
  have h := congrArg (fun A : InducedMap π s (permutedBlocks (Equiv.swap i j) π)
    (permutedParameter (Equiv.swap i j) s) => (A.val f).val g) hPU
  change (normalizingNumerator realParameterSystem (Equiv.swap i j)
      (fun l => [.character (d l)]) s * U.den s) * ((P.num s).val f).val g =
    (P.den s * normalizingDenominator realParameterSystem (Equiv.swap i j)
      (fun l => [.character (d l)]) a s) * ((U.num s).val f).val g at h
  rw [hs.1, hs.2, num_eval_of_regular U hUs] at h
  change (Complex.Gammaℝ (u + (ε : ℂ) + 1))⁻¹ * U.den s * ((P.num s).val f).val g = _ at h
  change ((P.num s).val f).val g =
    (P.den s * realNormalizedCharacterSwapScalar a (d i) (d j) (s i - s j)) *
      fourierMultiplier D (genericMultiplier u (ε : ℤ)) F t
  apply mul_left_cancel₀ (mul_ne_zero (inv_ne_zero hΓ₁) hUs)
  rw [h]
  have hv := congrFun (hU.trans (congrArg (fun H => _ • H) hangle)) t
  change ((U.value s).val f).val g = (Measure.addHaarScalarFactor μ.measure (volume : Measure ℝ) : ℂ) *
    (Complex.I ^ ε * (Complex.Gammaℝ (u + (ε : ℂ)) / Complex.Gammaℝ (u + (ε : ℂ) + 1)) *
      fourierMultiplier D (genericMultiplier u (ε : ℤ)) F t) at hv
  rw [hv, realNormalizedCharacterSwapScalar, realCharacterSwapPhase, ← parity_eq_natAbs]
  let e := (realParameterSystem.pairEpsilon [.character (d i)] [.character (d j).inverse]
    a (s i - s j) : ℂ)
  let c := (Measure.addHaarScalarFactor μ.measure (volume : Measure ℝ) : ℂ)
  let w := fourierMultiplier D (genericMultiplier u (ε : ℤ)) F t
  change (P.den s * ((Complex.Gammaℝ (u + (ε : ℂ)))⁻¹ * e)) *
      (U.den s * (c * (Complex.I ^ ε *
        (Complex.Gammaℝ (u + (ε : ℂ)) / Complex.Gammaℝ (u + (ε : ℂ) + 1)) * w))) =
    ((Complex.Gammaℝ (u + (ε : ℂ) + 1))⁻¹ * U.den s) *
      ((P.den s * ((c * Complex.I ^ ε) * e)) * w)
  field_simp [hΓ₀, hΓ₁]

private theorem multiplierDenominator_mul_fourierMultiplier (ε : ℤ) (D : ℕ)
    {u : ℂ} (hu : ∀ q < D, (ε : ℂ) + 2 * q + 1 + u ≠ 0) (F : ℝ → ℂ) (θ : ℝ) :
    multiplierDenominator ε D u * fourierMultiplier D (genericMultiplier u ε) F θ =
      (2 * (Real.pi : ℂ))⁻¹ *
        ∑ l ∈ Finset.Icc (-(D : ℤ)) D, (clearedMultiplier ε D l u * coeff l F) * expMode l θ := by
  rw [fourierMultiplier, mul_left_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro l hl
  have hl' : l.natAbs / 2 ≤ D := by
    have habs : |l| ≤ (D : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hl)
    have hnat : l.natAbs ≤ D := by
      exact_mod_cast (show (l.natAbs : ℤ) ≤ (D : ℤ) by rwa [Int.natCast_natAbs])
    exact (Nat.div_le_self _ _).trans hnat
  rw [← mul_assoc, ← mul_assoc, multiplierDenominator_mul_genericMultiplier ε hl' hu]

private theorem differentiable_difference (d : Fin n → RealCharacterData) (i j : Fin n) :
    Differentiable ℂ (difference d i j) :=
  (((differentiable_apply i).sub (differentiable_apply j)).add_const _).sub_const _

private theorem differentiable_scalar (a : ℝˣ) (d : Fin n → RealCharacterData) (i j : Fin n) :
    Differentiable ℂ (fun s : Fin n → ℂ =>
      realNormalizedCharacterSwapScalar a (d i) (d j) (s i - s j)) := by
  simp_rw [realNormalizedCharacterSwapScalar_eq]
  have ha : ((|(a : ℝ)| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr a.ne_zero)
  exact ((differentiable_difference d i j).const_cpow (Or.inl ha)).mul_const _

set_option maxHeartbeats 3200000 in
/-- The compact rotation Fourier coefficients of a normalized real adjacent
singleton value are the finite-mode multipliers times the residual scalar. -/
theorem normalized_value_orbit_coeff (hij : j.val = i.val + 1) (a : ℝˣ)
    (d : Fin n → RealCharacterData) (hπ : ∀ l, (π l).IsIrreducibleAdmissible)
    (hmem : ∀ l, RealRankOneStandardModule.characterVector (d l) ∈ (π l).space)
    (hχ : ∀ l (v : (π l).KFinite) g, v.val g = (realSingletonChar d l g : ℂ) * v.val 1)
    (P : MeromorphicFamily (B := singletons n) (B' := permutedShape (singletons n) (Equiv.swap i j))
      π (permutedBlocks (B := singletons n) (Equiv.swap i j) π) id
      (permutedParameter (B := singletons n) (Equiv.swap i j)))
    (hP : IsNormalizedPresentation realParameterSystem a (Equiv.swap i j) π P)
    {s : Fin n → ℂ} (hPs : P.IsRegularAt s)
    (hs : IsGenericParameter (difference d i j s) (((d i).parity + (d j).parity).val : ℤ))
    (f : inducedKFinite π s) (k : unitaryCompact ℝ n) (l : ℤ) :
    coeff l (orbit i.val ((P.value s).val f).val k) =
      realNormalizedCharacterSwapScalar a (d i) (d j) (s i - s j) *
        (genericMultiplier (difference d i j s) (((d i).parity + (d j).parity).val : ℤ) l *
          coeff l (orbit i.val f.val k)) := by
  obtain ⟨ds, U, hds, ⟨c, hU⟩, hPU⟩ := hP
  have hds' : ds = fun l => [.character (d l)] := by
    funext l
    exact List.perm_singleton.mp (realLanglandsParameter_perm_of_unique realLanglandsQuotientUnique
      (hπ l) (hds l) (isRealLanglandsParameter_singleton_of_mem (π l) (d l) (hmem l)))
  subst ds
  let u := difference d i j
  let ε : ℤ := (((d i).parity + (d j).parity).val : ℤ)
  let α (t : Fin n → ℂ) := realNormalizedCharacterSwapScalar a (d i) (d j) (t i - t j)
  let F := orbit i.val f.val k
  obtain ⟨D, hF⟩ := orbit_trigPoly (i := i) (by omega) f k
  have hOrb : orbit i.val ((P.value s).val f).val k =
      α s • fourierMultiplier D (genericMultiplier (u s) ε) F := by
    funext θ
    let q : unitaryCompact ℝ n := ⟨blockRotation n i.val θ * k.val,
      mul_mem (blockRotation_mem_unitaryCompact n i.val θ) k.property⟩
    let L (t : Fin n → ℂ) := multiplierDenominator ε D (u t) *
      P.chartNumerator t (compactRestriction f) q 1
    let W (t : Fin n → ℂ) := (2 * (Real.pi : ℂ))⁻¹ *
      ∑ v ∈ Finset.Icc (-(D : ℤ)) D, (clearedMultiplier ε D v (u t) * coeff v F) * expMode v θ
    let R (t : Fin n → ℂ) := (P.den t * α t) * W t
    have hu : Differentiable ℂ u := differentiable_difference d i j
    have hL : Differentiable ℂ L :=
      ((differentiable_multiplierDenominator ε D).comp hu).mul
        (P.chartNumerator_differentiable (compactRestriction f) q 1)
    have hW : Differentiable ℂ W :=
      (Differentiable.fun_sum fun v _ =>
        (((differentiable_clearedMultiplier ε D v).comp hu).mul_const _).mul_const _).const_mul _
    have hR : Differentiable ℂ R := (P.den_differentiable.mul (differentiable_scalar a d i j)).mul hW
    let C := max c (-((d i).exponent - (d j).exponent).re)
    let V : Set (Fin n → ℂ) :=
      {t | ∀ ij ∈ permutationInversions n (Equiv.swap i j), C < (t ij.1 - t ij.2).re}
    obtain ⟨hopen, t₀, ht₀⟩ :=
      inversionChamber_open_nonempty (B := singletons n) (σ := Equiv.swap i j) C
    have he (t : Fin n → ℂ) (ht : t ∈ V) : L t = R t := by
      have hgap := ht (i, j) (by rw [permutationInversions_adjacentSwap hij.symm]; simp)
      have hpos : 0 < (u t).re := by
        have h := (le_max_right c (-((d i).exponent - (d j).exponent).re)).trans_lt hgap
        simp only [u, difference, Complex.add_re, Complex.sub_re] at h ⊢
        linarith
      obtain ⟨hUs, hI⟩ := hU t (fun p hp => (le_max_left _ _).trans_lt (ht p hp))
      let v := changeExponents (singletons n) π s t f
      have hvc : compactRestriction v = compactRestriction f :=
        compactRestriction_changeExponents (singletons n) π s t f
      have hv : orbit i.val v.val k = F := by
        funext β
        let kv : unitaryCompact ℝ n := ⟨blockRotation n i.val β * k.val,
          mul_mem (blockRotation_mem_unitaryCompact n i.val β) k.property⟩
        change v.val kv.val = f.val kv.val
        rw [apply_eq_compactRestriction_one, apply_eq_compactRestriction_one, hvc]
      have hvD : orbit i.val v.val k ∈ trigPoly D := hv ▸ hF
      have h := congrFun (normalized_num_orbit_on_convergence hij a d hχ P U t hUs hI (hPU t)
        hpos v k hvD) θ
      rw [hv] at h
      change ((P.num t).val v).val q.val =
        (P.den t * α t) * fourierMultiplier D (genericMultiplier (u t) ε) F θ at h
      rw [num_apply_compact P t v q, hvc] at h
      have hden (m : ℕ) : (ε : ℂ) + 2 * m + 1 + u t ≠ 0 :=
        genericSeq_denom_ne_zero_of_ne
          (ne_neg_of_re_nonneg hpos.le (show 0 ≤ ε by simp [ε])) m
      change multiplierDenominator ε D (u t) * P.chartNumerator t (compactRestriction f) q 1 =
        (P.den t * α t) * W t
      rw [h, mul_left_comm, multiplierDenominator_mul_fourierMultiplier ε D (fun m _ => hden m)]
    have hz : (fun t => L t - R t) = 0 := eq_zero_of_eventuallyEq_zero (hL.sub hR)
      (Filter.eventually_of_mem (hopen.mem_nhds ht₀) fun t ht => sub_eq_zero.mpr (he t ht))
    have h := sub_eq_zero.mp (congrFun hz s)
    have hden (m : ℕ) : (ε : ℂ) + 2 * m + 1 + u s ≠ 0 :=
      genericSeq_denom_ne_zero_of_ne hs.2 m
    have hW' : multiplierDenominator ε D (u s) * fourierMultiplier D (genericMultiplier (u s) ε) F θ =
        W s := multiplierDenominator_mul_fourierMultiplier ε D (fun m _ => hden m) F θ
    change multiplierDenominator ε D (u s) * P.chartNumerator s (compactRestriction f) q 1 =
      (P.den s * α s) * W s at h
    rw [← num_apply_compact P s f q, num_eval_of_regular P hPs, ← hW'] at h
    change ((P.value s).val f).val q.val = α s * fourierMultiplier D (genericMultiplier (u s) ε) F θ
    apply mul_left_cancel₀ (mul_ne_zero (multiplierDenominator_ne_zero ε (fun m _ => hden m)) hPs)
    simpa only [mul_assoc, mul_comm, mul_left_comm] using h
  rw [hOrb, coeff_smul, coeff_fourierMultiplier hF]

/-- The fixed-compact-orbit formula for normalized real singleton values. -/
def RealSingletonNormalizedFourierValueStatement : Prop :=
  ∀ {n : ℕ} {i j : Fin n} {π : Blocks ℝ (singletons n)},
    j.val = i.val + 1 → ∀ (a : ℝˣ) (d : Fin n → RealCharacterData),
    (∀ l, (π l).IsIrreducibleAdmissible) →
    (∀ l, RealRankOneStandardModule.characterVector (d l) ∈ (π l).space) →
    (∀ l (v : (π l).KFinite) g, v.val g = (realSingletonChar d l g : ℂ) * v.val 1) →
    ∀ (P : MeromorphicFamily (B := singletons n) (B' := permutedShape (singletons n) (Equiv.swap i j))
        π (permutedBlocks (B := singletons n) (Equiv.swap i j) π) id
        (permutedParameter (B := singletons n) (Equiv.swap i j))),
    IsNormalizedPresentation realParameterSystem a (Equiv.swap i j) π P →
    ∀ {s : Fin n → ℂ}, P.IsRegularAt s →
    IsGenericParameter (difference d i j s) (((d i).parity + (d j).parity).val : ℤ) →
    ∀ (f : inducedKFinite π s) (k : unitaryCompact ℝ n) (l : ℤ),
      coeff l (orbit i.val ((P.value s).val f).val k) =
        realNormalizedCharacterSwapScalar a (d i) (d j) (s i - s j) *
          (genericMultiplier (difference d i j s) (((d i).parity + (d j).parity).val : ℤ) l *
            coeff l (orbit i.val f.val k))

theorem realSingletonNormalizedFourierValue : RealSingletonNormalizedFourierValueStatement :=
  @normalized_value_orbit_coeff

end RealSingletonFourier
end Langlands.NormalizedIntertwining.Archimedean
