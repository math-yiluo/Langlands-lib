import Langlands.Representation.Archimedean.ComplexExponentDeformation
import Langlands.Representation.Archimedean.ComplexStrictSwapIntegral
import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentPresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonPrincipalSeries

/-! # Nonvanishing of the strict complex adjacent singleton integral -/

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean BlockShape
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open ComplexExponentDeformation (shiftCharacter)
open ComplexPermutation (complexPositionCharacter_eq_get complexPositionCharacter_of_length_le)

set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} {i j : Fin n}

/-- The complex standard module parameter list of the spectrally twisted singleton characters. -/
def complexSingletonStandardParameters (d : Fin n → ComplexCharacterData) (s : Fin n → ℂ) :
    List ComplexCharacterData := List.ofFn fun k => shiftCharacter (d k) (s k)

private theorem complexSingletonTwistedCharacter_eq (d : Fin n → ComplexCharacterData)
    (s : Fin n → ℂ) :
    singletonTwistedCharacter (complexSingletonChar d) s =
      complexPositionCharacter (complexSingletonStandardParameters d s) := by
  funext k a
  by_cases hk : k < n
  · have hlist : k < (complexSingletonStandardParameters d s).length := by
      simpa [complexSingletonStandardParameters] using hk
    rw [complexPositionCharacter_eq_get _ k hlist]
    simp only [singletonTwistedCharacter, dite_eq_left hk, singletonCoordinateWeight,
      Pi.zero_apply, add_zero, complexSingletonStandardParameters, List.get_ofFn, complexSingletonChar,
      MonoidHom.comp_apply, ContinuousMonoidHom.coe_toMonoidHom, normalizedAbsUnits_apply,
      Complex.finrank_real_complex]
    let l : Fin n := ⟨k, hk⟩
    have hd : Matrix.GeneralLinearGroup.det (GeneralLinear.scalar a : Langlands.GeneralLinear 1 ℂ) = a := by
      simp [GeneralLinear.scalar, Matrix.GeneralLinearGroup.det_scalar]
    have hpos : 0 < ‖(a : ℂ)‖ := norm_pos_iff.mpr a.ne_zero
    have hpow : ((‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ s l = (‖(a : ℂ)‖ : ℂ) ^ (2 * s l) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (pow_pos hpos 2).ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
        ← Complex.ofReal_log (pow_pos hpos 2).le, ← Complex.ofReal_log hpos.le, Real.log_pow]
      push_cast
      congr 1
      ring
    change ((‖(a : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ s l *
        ((d l).character (Matrix.GeneralLinearGroup.det (GeneralLinear.scalar a)) : ℂ) =
      ((shiftCharacter (d l) (s l)).character a : ℂ)
    rw [hd, hpow, (d l).character_eq, (shiftCharacter (d l) (s l)).character_eq]
    change _ = ((a : ℂ) / (‖(a : ℂ)‖ : ℂ)) ^ (d l).weight *
      (‖(a : ℂ)‖ : ℂ) ^ (2 * ((d l).exponent + s l))
    rw [mul_add, Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]
    ring
  · have hlist : (complexSingletonStandardParameters d s).length ≤ k := by
      simpa [complexSingletonStandardParameters] using le_of_not_gt hk
    simp only [singletonTwistedCharacter, dite_eq_right hk, complexPositionCharacter_of_length_le _ _ hlist]

/-- The actual twisted singleton induction agrees with the compact-finite complex standard module. -/
theorem inducedKFinite_complexSingletons_eq_standard
    {π : Blocks ℂ (singletons n)} (d : Fin n → ComplexCharacterData)
    (hχ : ∀ k (v : (π k).KFinite) g, v.val g = (complexSingletonChar d k g : ℂ) * v.val 1)
    (hχmem : ∀ k, (fun g => (complexSingletonChar d k g : ℂ)) ∈ (π k).space) (s : Fin n → ℂ) :
    inducedKFinite π s = kFiniteFunctions (complexStandardModule n (complexSingletonStandardParameters d s))
      (unitaryCompact ℂ n) := by
  rw [inducedKFinite_singletons_eq_principalSeries (complexSingletonChar d) hχ hχmem,
    complexSingletonTwistedCharacter_eq]

private theorem complex_adjacentSignedChart_eq (hij : j.val = i.val + 1) (z : ℂ) :
    adjacentSignedChart ℂ i j (by omega) z =
      (singletons n).leviEmbedding ℂ (singletonLevi ℂ (adjacentDiagonal ℂ i j (-1) 1)) *
        ComplexSwapJacquet.chart i j hij z := by
  have hw : permutation n ℂ (Equiv.swap i j) = Matrix.GeneralLinearGroup.swap ℂ i j :=
    Units.ext (permutation_swap_val (F := ℂ) i j)
  rw [adjacentSignedChart, ComplexSwapJacquet.chart, leviEmbedding_singletonLevi, hw]

/-- An absolutely convergent complex singleton swap integral on the strict half-plane
of the effective exponent difference gives a nonzero map. -/
theorem complex_adjacentSingleton_intertwiningIntegral_ne_zero (hij : j.val = i.val + 1)
    {π : Blocks ℂ (singletons n)} (d : Fin n → ComplexCharacterData)
    (hχ : ∀ k (v : (π k).KFinite) g, v.val g = (complexSingletonChar d k g : ℂ) * v.val 1)
    (hχmem : ∀ k, (fun g => (complexSingletonChar d k g : ℂ)) ∈ (π k).space)
    {μ : AdditiveHaarMeasure ℂ} {s : Fin n → ℂ}
    {A : InducedMap π s (permutedBlocks (adjacentPerm i j) π) (permutedParameter (adjacentPerm i j) s)}
    (hA : IsIntertwiningIntegral μ (adjacentPerm i j) π s A)
    (hs : 0 < (s i - s j + (d i).exponent - (d j).exponent).re) : A ≠ 0 := by
  let ds := complexSingletonStandardParameters d s
  let pre := ds.take i.val
  let post := ds.drop (j.val + 1)
  let x := shiftCharacter (d i) (s i)
  let y := shiftCharacter (d j) (s j)
  have hlen : ds.length = n := by simp [ds, complexSingletonStandardParameters]
  have hi : i.val = pre.length := by simp [pre, hlen]
  have hsplit : ds = pre ++ x :: y :: post := by
    have hi' : i.val < ds.length := by simpa only [hlen] using i.isLt
    have hj' : i.val + 1 < ds.length := by simpa only [hlen, ← hij] using j.isLt
    calc
      ds = pre ++ ds.drop i.val := (List.take_append_drop _ _).symm
      _ = _ := by
        rw [List.drop_eq_getElem_cons hi', List.drop_eq_getElem_cons hj']
        simp [ds, complexSingletonStandardParameters, x, y, post, ← hij]
  have hxy : 0 < (x.exponent - y.exponent).re := by
    change 0 < (((d i).exponent + s i) - ((d j).exponent + s j)).re
    convert hs using 2
    ring
  have hL := ComplexSwapJacquet.strictSwapIntegral_ne_zero pre post x y i j hi hij hxy
  intro hzero
  apply hL
  apply LinearMap.ext
  intro f
  have hf : f.val ∈ inducedKFinite π s := by
    rw [inducedKFinite_complexSingletons_eq_standard d hχ hχmem]
    change f.val ∈ kFiniteFunctions (complexStandardModule n ds) (unitaryCompact ℂ n)
    rw [hsplit]
    exact f.property
  let v : inducedKFinite π s := ⟨f.val, hf⟩
  have hA₁ := (hA v 1).2
  rw [hzero] at hA₁
  have hz : (∫ x, adjacentSwapIntegrand ℂ i j v.val 1 x ∂(Measure.pi fun _ => μ.measure)) = 0 := by
    simpa [adjacentSwapIntegrand, mul_one] using hA₁
  let := adjacentSwapCoordinatesUnique hij
  let coord := MeasurableEquiv.funUnique
    (InversionCoordinates (singletons n) (Equiv.swap i j)) ℂ
  have hcoord : MeasurePreserving coord (Measure.pi fun _ => μ.measure) μ.measure :=
    measurePreserving_adjacentSwapCoordinate ℂ hij μ.measure
  have hchart : adjacentSwapIntegrand ℂ i j v.val 1 =
      (fun z => v.val (adjacentSignedChart ℂ i j (by omega) z)) ∘ coord := by
    funext ξ
    simp only [adjacentSwapIntegrand, inv_weyl_mul_inversionRadical_adjacent ℂ hij,
      mul_one, Function.comp_apply]
    rfl
  have heq : (∫ x, adjacentSwapIntegrand ℂ i j v.val 1 x ∂(Measure.pi fun _ => μ.measure)) =
      ∫ z, v.val (adjacentSignedChart ℂ i j (by omega) z) ∂μ.measure := by
    rw [hchart]
    exact hcoord.integral_comp' (fun z : ℂ => v.val (adjacentSignedChart ℂ i j (by omega) z))
  rw [heq] at hz
  let m := singletonLevi ℂ (adjacentDiagonal ℂ i j (-1) 1)
  let α := characterInducingMultiplier (complexSingletonChar d) s m
  have hval (z : ℂ) : v.val (adjacentSignedChart ℂ i j (by omega) z) =
      α * f.val (ComplexSwapJacquet.chart i j hij z) := by
    rw [complex_adjacentSignedChart_eq hij, inducedKFinite_character_covariance (complexSingletonChar d) hχ]
  have hα : α ≠ 0 := mul_ne_zero (inducingCharacter_ne_zero s m)
    (Finset.prod_ne_zero_iff.mpr fun k _ => Units.ne_zero _)
  let c := Measure.addHaarScalarFactor μ.measure (volume : Measure ℂ)
  have hμ : μ.measure = c • volume := Measure.isAddLeftInvariant_eq_smul _ _
  have hc : (c : ℂ) ≠ 0 := by
    exact_mod_cast (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ.measure
      (volume : Measure ℂ)).ne'
  simp_rw [hval] at hz
  rw [hμ, integral_smul_nnreal_measure, NNReal.smul_def, Complex.real_smul, integral_const_mul] at hz
  change (∫ z, f.val (ComplexSwapJacquet.chart i j hij z)) = 0
  have hscaled := (mul_eq_zero.mp hz).resolve_left hc
  exact (mul_eq_zero.mp hscaled).resolve_left hα

/-- In the strict half-plane the complex adjacent singleton integral exists as a
nonzero intertwining map. -/
theorem exists_complex_adjacentSingleton_intertwiningIntegral_ne_zero (hij : j.val = i.val + 1)
    {π : Blocks ℂ (singletons n)} (d : Fin n → ComplexCharacterData)
    (hχ : ∀ k (v : (π k).KFinite) g, v.val g = (complexSingletonChar d k g : ℂ) * v.val 1)
    (hχmem : ∀ k, (fun g => (complexSingletonChar d k g : ℂ)) ∈ (π k).space)
    (μ : AdditiveHaarMeasure ℂ) (s : Fin n → ℂ)
    (hs : 0 < (s i - s j + (d i).exponent - (d j).exponent).re) :
    ∃ A, IsIntertwiningIntegral μ (adjacentPerm i j) π s A ∧ A ≠ 0 := by
  obtain ⟨A, hA⟩ := exists_adjacentIntertwining hij (complexSingletonChar d) hχ hχmem μ
    (complex_integral_comp_mul μ) fun f g => complex_adjacent_dominated d hχ hij μ hs f g
  exact ⟨A, hA, complex_adjacentSingleton_intertwiningIntegral_ne_zero hij d hχ hχmem hA hs⟩

open ComplexSwapJacquet

/-- The adjacent complex singleton integral admits a compact-flat test section with one radial
power as its integrand, up to a nonzero constant from the signed Weyl representative. -/
def ComplexSingletonAdjacentRadialTest : Prop :=
  ∀ (n : ℕ) (i j : Fin n) (hij : j.val = i.val + 1)
    (π : Blocks ℂ (singletons n)) (d : Fin n → ComplexCharacterData),
    (∀ k (v : (π k).KFinite) g, v.val g = (complexSingletonChar d k g : ℂ) * v.val 1) →
    (∀ k, (fun g => (complexSingletonChar d k g : ℂ)) ∈ (π k).space) →
    ∃ (f : ∀ t : Fin n → ℂ, inducedKFinite π t) (α : ℂ), α ≠ 0 ∧
      (∀ t, compactRestriction (f t) = compactRestriction (f 0)) ∧
      ∀ (t : Fin n → ℂ) (z : ℂ),
        (f t).val (adjacentSignedChart ℂ i j (by omega) z) =
          α * Complex.exp ((-1 - (t i - t j + (d i).exponent - (d j).exponent) -
            (((d i).weight - (d j).weight).natAbs : ℂ) / 2) *
            (Real.log (1 + ‖z‖ ^ 2) : ℂ))

set_option maxHeartbeats 850000 in
/-- The minor test vector translated by the adjacent permutation has the required radial
evaluation. On the compact group its Gram determinants are all one. -/
theorem complexSingletonAdjacentRadialTest : ComplexSingletonAdjacentRadialTest := by
  intro n i j hij π d hχ hχmem
  let ds := complexSingletonStandardParameters d
  let w := Matrix.GeneralLinearGroup.swap (R := ℂ) i j
  let f (t : Fin n → ℂ) : Langlands.GeneralLinear n ℂ → ℂ :=
    fun g => nzFunction n (ds t) (↑(g * w) : Matrix (Fin n) (Fin n) ℂ)
  have hf (t : Fin n → ℂ) : f t ∈ inducedKFinite π t := by
    rw [inducedKFinite_complexSingletons_eq_standard d hχ hχmem]
    exact rightTranslation_mem_kFiniteFunctions_complexStandardModule n _
      (nzFunction_mem_kFiniteFunctions _) (swap_mem_unitaryCompact i j)
  let F (t : Fin n → ℂ) : inducedKFinite π t := ⟨f t, hf t⟩
  let a := adjacentDiagonal ℂ i j (-1) 1
  let α : ℂ := ∏ l, (complexSingletonChar d l (GeneralLinear.scalar (a l)) : ℂ)
  have hα : α ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => Units.ne_zero _
  have hαt (t : Fin n → ℂ) :
      characterInducingMultiplier (complexSingletonChar d) t (singletonLevi ℂ a) = α := by
    rw [characterInducingMultiplier_singletonLevi]
    refine Finset.prod_congr rfl fun l _ => ?_
    simp only [singletonCoordinateWeight, a, adjacentDiagonal]
    split_ifs <;> simp [normalizedAbsUnits_apply]
  refine ⟨F, α, hα, ?_, ?_⟩
  · intro t
    funext k m
    change (inducingCharacter (singletons n) t m)⁻¹ *
      (F t).val ((singletons n).leviEmbedding ℂ m * k.val) =
      (inducingCharacter (singletons n) 0 m)⁻¹ *
        (F 0).val ((singletons n).leviEmbedding ℂ m * k.val)
    rw [inducedKFinite_character_covariance (complexSingletonChar d) hχ,
      inducedKFinite_character_covariance (complexSingletonChar d) hχ]
    simp only [characterInducingMultiplier, ← mul_assoc,
      inv_mul_cancel₀ (inducingCharacter_ne_zero t m),
      inv_mul_cancel₀ (inducingCharacter_ne_zero (0 : Fin n → ℂ) m), one_mul]
    congr 1
    have hkw : k.val * w ∈ unitaryCompact ℂ n :=
      (unitaryCompact ℂ n).mul_mem k.2 (swap_mem_unitaryCompact i j)
    let M : Matrix (Fin n) (Fin n) ℂ := ↑(k.val * w)
    have hgram (l : ℕ) : lowGram l M = 1 := by
      rw [← lowGram_one (n := n) l, ← lowGram_mul_unitary l 1 hkw, Matrix.one_mul]
    change nzFunction n (ds t) M = nzFunction n (ds 0) M
    unfold nzFunction
    refine Finset.prod_congr rfl fun l _ => ?_
    simp only [nzFactor, minorFactor, hgram, Complex.one_re, Real.log_one, Complex.ofReal_zero,
      mul_zero, Complex.exp_zero, mul_one]
    have weights_eq (m : ℕ) (a b : Fin m → ComplexCharacterData)
        (hab : ∀ l, (a l).weight = (b l).weight) (k : ℕ) :
        posWeight (List.ofFn a) k = posWeight (List.ofFn b) k := by
      induction m generalizing k with
      | zero => simp [posWeight]
      | succ m ih =>
        rw [List.ofFn_succ, List.ofFn_succ]
        cases k with
        | zero => exact hab 0
        | succ k => exact ih _ _ (fun l => hab l.succ) k
    have he (k : ℕ) : posWeight (ds t) k = posWeight (ds 0) k :=
      weights_eq n (fun l => shiftCharacter (d l) (t l))
        (fun l => shiftCharacter (d l) 0) (fun _ => rfl) k
    rw [show nzWeight (ds t) = nzWeight (ds 0) from congrArg tele (funext he)]
  · intro t z
    rw [complex_adjacentSignedChart_eq hij, inducedKFinite_character_covariance
      (complexSingletonChar d) hχ, hαt]
    congr 1
    change nzFunction n (ds t)
      (Matrix.swap ℂ i j * Matrix.transvection i j z * Matrix.swap ℂ i j) = _
    rw [swap_mul_transvection_mul_swap, nzFunction_transvection hij]
    congr 2
    let pre := (ds t).take i.val
    let post := (ds t).drop (j.val + 1)
    let x := shiftCharacter (d i) (t i)
    let y := shiftCharacter (d j) (t j)
    have hlen : (ds t).length = n := by simp [ds, complexSingletonStandardParameters]
    have hi : pre.length = i.val := by simp [pre, hlen]
    have hj : j.val = pre.length + 1 := hij.trans (congrArg (· + 1) hi.symm)
    have hsplit : ds t = pre ++ x :: y :: post := by
      have hi' : i.val < (ds t).length := by simpa only [hlen] using i.isLt
      have hj' : i.val + 1 < (ds t).length := by simpa only [hlen, ← hij] using j.isLt
      calc
        ds t = pre ++ (ds t).drop i.val := (List.take_append_drop _ _).symm
        _ = _ := by
          rw [List.drop_eq_getElem_cons hi', List.drop_eq_getElem_cons hj']
          simp [ds, complexSingletonStandardParameters, x, y, post, ← hij]
    have hw : nzWeight (ds t) j = (d j).weight - (d i).weight := by
      rw [hj, hsplit]
      change posWeight _ (pre.length + 1) - posWeight _ pre.length = _
      rw [posWeight_append_cons_succ, posWeight_append_cons]
      rfl
    have he : nzExponent n (ds t) j =
        -1 - (t i - t j + (d i).exponent - (d j).exponent) := by
      rw [hj, hsplit]
      change nzFullExponent n _ (pre.length + 1) - nzFullExponent n _ pre.length = _
      rw [nzFullExponent, nzFullExponent, posExponent_append_cons_succ, posExponent_append_cons]
      change (d j).exponent + t j + _ - ((d i).exponent + t i + _) = _
      push_cast
      ring
    have hwt := Int.toNat_add_toNat_neg_eq_natAbs ((d j).weight - (d i).weight)
    have habs : ((d j).weight - (d i).weight).natAbs =
        ((d i).weight - (d j).weight).natAbs := by
      rw [← show -((d i).weight - (d j).weight) = (d j).weight - (d i).weight by ring,
        Int.natAbs_neg]
    rw [habs] at hwt
    have hwtC :
        ((((d j).weight - (d i).weight).toNat : ℕ) : ℂ) +
            (((-((d j).weight - (d i).weight)).toNat : ℕ) : ℂ) =
          (((d i).weight - (d j).weight).natAbs : ℂ) := by
      exact_mod_cast hwt
    rw [he, hw, hwtC]

end Langlands.NormalizedIntertwining.Archimedean
