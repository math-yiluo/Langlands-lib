import Langlands.Representation.Archimedean.RealStandardBlockPolynomial
import Langlands.Representation.Archimedean.PartialSqIntegral
import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentPresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonPrincipalSeries

/-! # Nonvanishing of the strict real adjacent singleton integral -/

noncomputable section

open MeasureTheory Set
open scoped NNReal Matrix.Norms.Operator

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean BlockShape
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open GramFormula RealGramFunction RealBlockRotation
open RealSwapLandingRankOne (cotan cotan_image sin_pos_of_mem_Ioo)

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {i j : Fin n}

/-- The compact polynomial of the real singleton test vector, taking one matrix
entry to the power of the sign parity in each row. -/
def realSingletonTestPolynomial (d : Fin n → RealCharacterData) (σ : Equiv.Perm (Fin n)) :
    MvPolynomial (Fin n × Fin n) ℂ :=
  ∏ k, MvPolynomial.X (k, σ k) ^ (d k).parity.val

private theorem realSingletonTwistedCharacter_apply (d : Fin n → RealCharacterData)
    (s : Fin n → ℂ) (k : Fin n) (a : ℝˣ) :
    singletonTwistedCharacter (realSingletonChar d) s k.val a =
      (((a : ℝ) / |(a : ℝ)| : ℝ) : ℂ) ^ (d k).parity.val *
        ((|(a : ℝ)| : ℝ) : ℂ) ^ ((d k).exponent + s k) := by
  have hd : Matrix.GeneralLinearGroup.det (GeneralLinear.scalar a : Langlands.GeneralLinear 1 ℝ) = a := by
    simp [GeneralLinear.scalar, Matrix.GeneralLinearGroup.det_scalar]
  simp only [singletonTwistedCharacter, dite_eq_left k.isLt, singletonCoordinateWeight,
    Pi.zero_apply, add_zero, normalizedAbsUnits_apply, Module.finrank_self, pow_one, Real.norm_eq_abs,
    realSingletonChar, MonoidHom.comp_apply, ContinuousMonoidHom.coe_toMonoidHom, hd]
  change _ * ((d k).character a : ℂ) = _
  rw [(d k).character_eq,
    Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr (abs_ne_zero.mpr a.ne_zero))]
  ring

private theorem realSingletonTwistedCharacter_signUnit (d : Fin n → RealCharacterData)
    (s : Fin n → ℂ) (k : Fin n) (a : ℝˣ) :
    singletonTwistedCharacter (realSingletonChar d) s k.val (signUnit a) =
      ((signReal (a : ℝ) : ℝ) : ℂ) ^ (d k).parity.val := by
  rw [realSingletonTwistedCharacter_apply, abs_signUnit, Complex.ofReal_one, Complex.one_cpow,
    mul_one, div_one, signUnit_val]

private theorem realSingletonTestPolynomial_parity (d : Fin n → RealCharacterData)
    (s : Fin n → ℂ) (σ : Equiv.Perm (Fin n)) :
    HasSignParity (singletonTwistedCharacter (realSingletonChar d) s)
      (realSingletonTestPolynomial d σ) := by
  intro a Y
  simp only [realSingletonTestPolynomial, map_prod, map_pow, MvPolynomial.eval_X, mul_pow,
    Finset.prod_mul_distrib]
  rw [show (∏ k : Fin n, ((signReal (a k : ℝ) : ℝ) : ℂ) ^ (d k).parity.val) =
      ∏ k : Fin n, singletonTwistedCharacter (realSingletonChar d) s k.val (signUnit (a k)) from
    Finset.prod_congr rfl fun k _ => (realSingletonTwistedCharacter_signUnit d s k (a k)).symm]

private theorem realSingletonTwistedCharacter_signUnit_mul (d : Fin n → RealCharacterData)
    (s : Fin n → ℂ) (k : ℕ) (a : ℝˣ) :
    singletonTwistedCharacter (realSingletonChar d) s k a =
      singletonTwistedCharacter (realSingletonChar d) s k (signUnit a) *
        ((|(a : ℝ)| : ℝ) : ℂ) ^ (if h : k < n then (d ⟨k, h⟩).exponent + s ⟨k, h⟩ else 0) := by
  by_cases hk : k < n
  · let l : Fin n := ⟨k, hk⟩
    rw [dite_eq_left hk]
    change singletonTwistedCharacter (realSingletonChar d) s l.val a =
      singletonTwistedCharacter (realSingletonChar d) s l.val (signUnit a) * _
    rw [realSingletonTwistedCharacter_apply, realSingletonTwistedCharacter_signUnit,
      RealStandardNontrivial.div_abs_eq_signReal]
  · simp [singletonTwistedCharacter, hk]

set_option maxHeartbeats 450000 in
private theorem realSingletonTestPolynomial_rotation (d : Fin n → RealCharacterData)
    (hij : j.val = i.val + 1) (θ : ℝ) :
    MvPolynomial.eval (fun p : Fin n × Fin n =>
      ((blockRotation n i θ : Matrix (Fin n) (Fin n) ℝ) p.1 p.2 : ℂ))
      (realSingletonTestPolynomial d (Equiv.swap i j)) =
      (-1 : ℂ) ^ (d i).parity.val * (Real.sin θ : ℂ) ^ ((d i).parity.val + (d j).parity.val) := by
  classical
  have hp : (i : ℕ) + 1 < n := hij ▸ j.isLt
  have hne : i ≠ j := by omega
  let P (k : Fin n) :=
    ((blockRotation n i θ : Matrix (Fin n) (Fin n) ℝ) k (Equiv.swap i j k) : ℂ) ^ (d k).parity.val
  have hPi : P i = (-(Real.sin θ : ℂ)) ^ (d i).parity.val := by
    unfold P
    rw [Equiv.swap_apply_left, blockRotation_apply hp θ i j]
    simp [hij]
  have hPj : P j = (Real.sin θ : ℂ) ^ (d j).parity.val := by
    unfold P
    rw [Equiv.swap_apply_right, blockRotation_apply hp θ j i]
    simp [hij]
  simp only [realSingletonTestPolynomial, map_prod, map_pow, MvPolynomial.eval_X]
  change ∏ k, P k = _
  calc
    _ = ∏ k ∈ ({i, j} : Finset (Fin n)), P k := by
      symm
      apply Finset.prod_subset (Finset.subset_univ _)
      intro k _ hk
      have hki : k ≠ i := fun h => hk (by simp [h])
      have hkj : k ≠ j := fun h => hk (by simp [h])
      have hki' : k.val ≠ i.val := Fin.val_injective.ne hki
      have hkj' : k.val ≠ i.val + 1 := by rw [← hij]; exact Fin.val_injective.ne hkj
      unfold P
      rw [Equiv.swap_apply_of_ne_of_ne hki hkj, blockRotation_apply hp θ k k]
      simp [hki', hkj']
    _ = _ := by
      rw [Finset.prod_insert (by simpa using hne), Finset.prod_singleton, hPi, hPj,
        ← neg_one_mul (Real.sin θ : ℂ), mul_pow, mul_assoc, ← pow_add]

private theorem real_cotan_cpow (v : ℂ) {θ : ℝ} (hθ : 0 < Real.sin θ) :
    ((1 + cotan θ ^ 2 : ℝ) : ℂ) ^ (-v / 2) = (Real.sin θ : ℂ) ^ v := by
  have hcot : 1 + cotan θ ^ 2 = (Real.sin θ ^ 2)⁻¹ := by
    rw [cotan, ← one_div, div_pow]
    apply (eq_div_iff (pow_ne_zero _ hθ.ne')).2
    field_simp
    nlinarith [Real.sin_sq_add_cos_sq θ]
  let S : ℂ := Real.sin θ
  have hbase : (((Real.sin θ ^ 2)⁻¹ : ℝ) : ℂ) = S ^ (-(2 : ℂ)) := by
    rw [Complex.cpow_neg, show S ^ (2 : ℂ) = S ^ (2 : ℕ) from Complex.cpow_natCast S 2]
    simp [S]
  have harg : (Complex.log S * (-(2 : ℂ))).im = 0 := by
    dsimp [S]
    rw [← Complex.ofReal_log hθ.le]
    simp [Complex.mul_im]
  rw [hcot, hbase, ← Complex.cpow_mul _ (by rw [harg]; linarith [Real.pi_pos])
    (by rw [harg]; exact Real.pi_pos.le)]
  congr 1
  ring

/-- An absolutely convergent real singleton swap integral on the strict half-plane
of the effective exponent difference gives a nonzero map. -/
theorem real_adjacentSingleton_intertwiningIntegral_ne_zero (hij : j.val = i.val + 1)
    {π : Blocks ℝ (singletons n)} (d : Fin n → RealCharacterData)
    (hχ : ∀ k (v : (π k).KFinite) g, v.val g = (realSingletonChar d k g : ℂ) * v.val 1)
    (hχmem : ∀ k, (fun g => (realSingletonChar d k g : ℂ)) ∈ (π k).space)
    {μ : AdditiveHaarMeasure ℝ} {s : Fin n → ℂ}
    {A : InducedMap π s (permutedBlocks (adjacentPerm i j) π) (permutedParameter (adjacentPerm i j) s)}
    (hA : IsIntertwiningIntegral μ (adjacentPerm i j) π s A)
    (hs : 0 < (s i - s j + (d i).exponent - (d j).exponent).re) : A ≠ 0 := by
  let e (k : ℕ) := if h : k < n then (d ⟨k, h⟩).exponent + s ⟨k, h⟩ else 0
  let P := realSingletonTestPolynomial d (Equiv.swap i j)
  let f := gramFunction (shiftedExponent n e) P
  have hf : f ∈ inducedKFinite π s := by
    rw [inducedKFinite_singletons_eq_principalSeries (realSingletonChar d) hχ hχmem]
    exact gramFunction_mem_kFiniteFunctions e (realSingletonTwistedCharacter_signUnit_mul d s)
      (realSingletonTestPolynomial_parity d s (Equiv.swap i j))
  let v : inducedKFinite π s := ⟨f, hf⟩
  let u := s i - s j + (d i).exponent - (d j).exponent
  let β := -(u + 1 + ((d i).parity.val + (d j).parity.val : ℕ)) / 2
  let ε := (-1 : ℂ) ^ (d i).parity.val
  have hradial (z : ℝ) :
      v.val (adjacentSignedChart ℝ i j (by omega) z) = ε * ((1 + z ^ 2 : ℝ) : ℂ) ^ β := by
    have hz : z ∈ cotan '' Ioo 0 Real.pi := by rw [cotan_image]; exact mem_univ _
    obtain ⟨θ, hθ, rfl⟩ := hz
    have hsin := sin_pos_of_mem_Ioo hθ
    let k : Matrix.unitaryGroup (Fin n) ℝ :=
      ⟨(blockRotation n i θ).val, blockRotation_mem_unitaryCompact n i θ⟩
    have hk : Unitary.toUnits k = blockRotation n i θ := Units.ext rfl
    have hfθ : v.val (blockRotation n i θ) =
        ε * (Real.sin θ : ℂ) ^ ((d i).parity.val + (d j).parity.val) := by
      rw [← hk]
      dsimp only [v, f]
      rw [gramFunction_eq_extension, PrincipalSeriesExtension.extension_unitary]
      exact realSingletonTestPolynomial_rotation d hij θ
    have hev := eval_adjacentSignedChart_real d hχ hij v (1 : Langlands.GeneralLinear n ℝ) hsin
    simp only [mul_one] at hev
    rw [hev, hfθ]
    change (Real.sin θ : ℂ) ^ (u + 1) * (ε * _) = _
    rw [real_cotan_cpow (u + 1 + ((d i).parity.val + (d j).parity.val : ℕ)) hsin,
      ← Complex.cpow_natCast, mul_left_comm _ ε,
      ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hsin.ne')]
  intro hzero
  have hA₁ := (hA v 1).2
  rw [hzero] at hA₁
  have hz : (∫ x, adjacentSwapIntegrand ℝ i j v.val 1 x ∂(Measure.pi fun _ => μ.measure)) = 0 := by
    simpa [adjacentSwapIntegrand, mul_one] using hA₁
  let := adjacentSwapCoordinatesUnique hij
  let coord := MeasurableEquiv.funUnique
    (InversionCoordinates (singletons n) (Equiv.swap i j)) ℝ
  have hcoord : MeasurePreserving coord (Measure.pi fun _ => μ.measure) μ.measure := by
    exact measurePreserving_adjacentSwapCoordinate ℝ hij μ.measure
  have hchart : adjacentSwapIntegrand ℝ i j v.val 1 =
      (fun z => v.val (adjacentSignedChart ℝ i j (by omega) z)) ∘ coord := by
    funext ξ
    simp only [adjacentSwapIntegrand, inv_weyl_mul_inversionRadical_adjacent ℝ hij,
      mul_one, Function.comp_apply]
    rfl
  have heq : (∫ x, adjacentSwapIntegrand ℝ i j v.val 1 x ∂(Measure.pi fun _ => μ.measure)) =
      ∫ z, v.val (adjacentSignedChart ℝ i j (by omega) z) ∂μ.measure := by
    rw [hchart]
    exact hcoord.integral_comp' (fun z : ℝ => v.val (adjacentSignedChart ℝ i j (by omega) z))
  rw [heq] at hz
  let c := Measure.addHaarScalarFactor μ.measure (volume : Measure ℝ)
  have hμ : μ.measure = c • volume := Measure.isAddLeftInvariant_eq_smul _ _
  have hc : (c : ℂ) ≠ 0 := by
    exact_mod_cast (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ.measure
      (volume : Measure ℝ)).ne'
  have hε : ε ≠ 0 := pow_ne_zero _ (by norm_num)
  have hβ : β.re < -1 / 2 := by
    simp [β, u]
    have hn : (0 : ℝ) ≤ ((d i).parity.val + (d j).parity.val : ℕ) := by positivity
    push_cast at hn
    simp only [Complex.sub_re, Complex.add_re] at hs
    linarith
  simp_rw [hradial] at hz
  rw [hμ, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul, integral_const_mul] at hz
  have hscaled := (mul_eq_zero.mp hz).resolve_left hc
  exact PartialSqIntegral.lineIntegral_ne_zero hβ ((mul_eq_zero.mp hscaled).resolve_left hε)

/-- In the strict half-plane the real adjacent singleton integral exists as a
nonzero intertwining map. -/
theorem exists_real_adjacentSingleton_intertwiningIntegral_ne_zero (hij : j.val = i.val + 1)
    {π : Blocks ℝ (singletons n)} (d : Fin n → RealCharacterData)
    (hχ : ∀ k (v : (π k).KFinite) g, v.val g = (realSingletonChar d k g : ℂ) * v.val 1)
    (hχmem : ∀ k, (fun g => (realSingletonChar d k g : ℂ)) ∈ (π k).space)
    (μ : AdditiveHaarMeasure ℝ) (s : Fin n → ℂ)
    (hs : 0 < (s i - s j + (d i).exponent - (d j).exponent).re) :
    ∃ A, IsIntertwiningIntegral μ (adjacentPerm i j) π s A ∧ A ≠ 0 := by
  obtain ⟨A, hA⟩ := exists_adjacentIntertwining hij (realSingletonChar d) hχ hχmem μ
    (real_integral_comp_mul μ) fun f g => real_adjacent_dominated d hχ hij μ hs f g
  exact ⟨A, hA, real_adjacentSingleton_intertwiningIntegral_ne_zero hij d hχ hχmem hA hs⟩

end Langlands.NormalizedIntertwining.Archimedean
