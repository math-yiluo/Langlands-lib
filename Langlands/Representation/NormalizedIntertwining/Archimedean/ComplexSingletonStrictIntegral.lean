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

end Langlands.NormalizedIntertwining.Archimedean
