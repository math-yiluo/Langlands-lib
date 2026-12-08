import Langlands.Representation.NormalizedIntertwining.Archimedean.RealMixedPairOppositeCrossings
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealMixedPairScalarInverse
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealInducedPairBoundaryInverse
import Langlands.Representation.Archimedean.RealFiniteLayerRegularization

/-! Analytic normalization and inversion of the mixed-size real crossing maps. -/

noncomputable section

open scoped Topology

namespace Langlands.NormalizedIntertwining.Archimedean.RealMixedPair

open Filter Langlands.Archimedean Langlands.LocalFactor Langlands.LocalFactor.Archimedean
open RealBlockMultiplierAnalytic RealKTypeCount RealFiniteLayerRegularization
open RealExponentDeformation (evalAt evalAt_apply)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private abbrev Source (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData) :=
  KF 3 (source b c d)

private theorem source_le_principalSeries (b : Bool) (c : RealCharacterData)
    (d : ComplexCharacterData) : realStandardModule 3 (source b c d) ≤
      principalSeries ℝ 3 (realPositionCharacter (source b c d)) :=
  fun _ hf => hf.1

private theorem landedMap_exists_finiteRange (b : Bool) (c : RealCharacterData)
    (d : ComplexCharacterData) (f : Source b c d) :
    ∃ S : Submodule ℂ (Source (!b) c d), FiniteDimensional ℂ S ∧ ∀ z, landedMap b c d z f ∈ S := by
  obtain ⟨N, hN⟩ := exists_mem_layer_degreeLE (source_le_principalSeries b c d) f
  exact ⟨layer _ (degreeLE 3 N), finiteDimensional_layer (source_le_principalSeries (!b) c d) _,
    fun z => landedMap_mem_layer b c d z hN⟩

private theorem landedMap_zero_of_pole {b : Bool} {c : RealCharacterData} {d : ComplexCharacterData}
    (hd : 0 < d.weight.natAbs) (hz : 0 ≤ (relativeExponent b c d).re)
    (hp : gammaReal.IsPole (firstArgument b c d)) : landedMap b c d 0 = 0 := by
  ext f : 1
  apply Subtype.ext
  change (entireMap b c d 0 f).val = 0
  cases b
  · exact congrArg (fun v : KF 3 (expandedTarget false c d) => v.val)
      (RealMixedPairGammaMap.characterFirst_zero_of_pole c d hd hz hp f)
  · exact congrArg (fun v : KF 3 (expandedTarget true c d) => v.val)
      (RealMixedPairGammaMap.inducedFirst_zero_of_pole c d hd hz hp f)

private theorem exists_dividedCrossings {b : Bool} {c : RealCharacterData} {d : ComplexCharacterData}
    (hd : 0 < d.weight.natAbs) (hz : 0 ≤ (relativeExponent b c d).re) :
    ∃ U : ℂ → Source b c d →ₗ[ℂ] Source (!b) c d,
      (∀ f, IsWeaklyAnalyticAt (fun z => U z f) 0) ∧
      (∀ f, ∃ S : Submodule ℂ (Source (!b) c d), FiniteDimensional ℂ S ∧ ∀ z, U z f ∈ S) ∧
      ∀ z ≠ 0, U z = (z ^ poleOrder b c d)⁻¹ • landedMap b c d z := by
  by_cases hp : gammaReal.IsPole (firstArgument b c d)
  · have hderiv (f : Source b c d) :
        ∃ v, HasWeakDerivAt (fun z => landedMap b c d z f) v 0 := by
      obtain ⟨S, hdim, hS⟩ := landedMap_exists_finiteRange b c d f
      let : FiniteDimensional ℂ S := hdim
      obtain ⟨v, _, hv⟩ := exists_weakDerivAt_mem (landedMap_analytic b c d 0 f) S hS
      exact ⟨v, hv⟩
    refine ⟨removeSimplePole (landedMap b c d) hderiv, ?_, ?_, ?_⟩
    · intro f
      exact weaklyAnalyticAt_removeSimplePole _ hderiv (landedMap_zero_of_pole hd hz hp) f
        (landedMap_analytic b c d 0 f)
    · intro f
      obtain ⟨S, hdim, hS⟩ := landedMap_exists_finiteRange b c d f
      let : FiniteDimensional ℂ S := hdim
      exact ⟨S, hdim, removeSimplePole_mem _ hderiv f (landedMap_analytic b c d 0 f) S hS⟩
    · intro z hz₀
      simpa only [poleOrder, ite_eq_left hp, pow_one] using removeSimplePole_of_ne _ hderiv hz₀
  · refine ⟨landedMap b c d, landedMap_analytic b c d 0, landedMap_exists_finiteRange b c d, ?_⟩
    intro z _
    simp only [poleOrder, ite_eq_right hp, pow_zero, inv_one, one_smul]

private theorem coarseGammaRatio_differentiable (b : Bool) (c : RealCharacterData)
    (d : ComplexCharacterData) : Differentiable ℂ (coarseGammaRatio b c d) := by
  unfold coarseGammaRatio
  fun_prop

/-- Weakly analytic finite-layer continuation of the normalized mixed-size crossing formula. -/
def IsMixedPairGammaContinuation (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData)
    (T : ℂ → Source b c d →ₗ[ℂ] Source (!b) c d) : Prop :=
  (∀ f, IsWeaklyAnalyticAt (fun z => T z f) 0) ∧
  (∀ f, ∃ S : Submodule ℂ (Source (!b) c d), FiniteDimensional ℂ S ∧ ∀ z, T z f ∈ S) ∧
  ∀ z ≠ 0, T z = (coarseGammaRatio b c d z / reciprocalGamma b c d z) • landedMap b c d z

/-- Removing the central power from the landing map and dividing by the remaining
Gamma denominator yields the continuation on the closed half-plane. -/
theorem exists_mixedPairGammaContinuation {b : Bool} {c : RealCharacterData} {d : ComplexCharacterData}
    (hd : 0 < d.weight.natAbs) (hz : 0 ≤ (relativeExponent b c d).re) :
    ∃ T, IsMixedPairGammaContinuation b c d T := by
  obtain ⟨U, hU, hfinite, hUeq⟩ := exists_dividedCrossings hd hz
  obtain ⟨hD₀, hD⟩ := reducedDenominator_spec hd hz
  let a (z : ℂ) := coarseGammaRatio b c d z / reducedDenominator b c d z
  have ha : AnalyticAt ℂ a 0 := ((coarseGammaRatio_differentiable b c d).analyticAt 0).div
    ((reducedDenominator_differentiable b c d).analyticAt 0) hD₀
  refine ⟨fun z => a z • U z, ?_, ?_, ?_⟩
  · intro f ℓ
    simpa only [LinearMap.smul_apply, map_smul, smul_eq_mul] using ha.fun_mul (hU f ℓ)
  · intro f
    obtain ⟨S, hdim, hS⟩ := hfinite f
    exact ⟨S, hdim, fun z => S.smul_mem (a z) (hS z)⟩
  · intro z hz₀
    change a z • U z = _
    rw [hUeq z hz₀, smul_smul, hD z]
    congr 1
    simp only [a, div_eq_mul_inv, mul_inv_rev, mul_assoc]

private theorem reverse_relativeExponent (b : Bool) (c : RealCharacterData) (d : ComplexCharacterData) :
    relativeExponent (!b) c d = -relativeExponent b c d := by
  cases b <;> exact (neg_sub _ _).symm

private theorem coarseGammaRatio_ne_zero_at_wall {b : Bool} {c : RealCharacterData}
    {d : ComplexCharacterData} (hd : 0 < d.weight.natAbs)
    (hz : (relativeExponent b c d).re = 0) : coarseGammaRatio b c d 0 ≠ 0 := by
  unfold coarseGammaRatio
  apply div_ne_zero _ (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
  intro h
  have hr := congrArg Complex.re h
  simp only [add_zero, Complex.add_re, hz, Complex.div_ofNat_re, Complex.natCast_re, zero_add,
    Complex.zero_re] at hr
  exact (div_pos (by exact_mod_cast hd) (by norm_num) : 0 < (d.weight.natAbs : ℝ) / 2).ne' hr

/-- The opposite continuations compose at the wall to a nonzero scalar multiple
of the identity on the source functions. -/
theorem IsMixedPairGammaContinuation.injective_at_wall
    {b : Bool} {c : RealCharacterData} {d : ComplexCharacterData}
    {T : ℂ → Source b c d →ₗ[ℂ] Source (!b) c d}
    (hT : IsMixedPairGammaContinuation b c d T) (hd : 0 < d.weight.natAbs)
    (hz : (relativeExponent b c d).re = 0) : Function.Injective (T 0) := by
  have hz' : (relativeExponent (!b) c d).re = 0 := by
    rw [reverse_relativeExponent, Complex.neg_re, hz, neg_zero]
  obtain ⟨U, hU⟩ := exists_mixedPairGammaContinuation hd hz'.ge
  obtain ⟨A, hA, hA₀, hAeq⟩ := shiftedGammaQuotient_opposite_analytic b c d hd hz
  let a (z : ℂ) := coarseGammaRatio b c d z * coarseGammaRatio (!b) c d (-z) * A z
  have ha : AnalyticAt ℂ a 0 := by
    have hb := (coarseGammaRatio_differentiable (!b) c d).analyticAt (-(0 : ℂ))
    exact (((coarseGammaRatio_differentiable b c d).analyticAt 0).mul
      (hb.comp analyticAt_id.neg)).mul hA
  have ha₀ : a 0 ≠ 0 := by
    simpa only [a, neg_zero] using
      mul_ne_zero (mul_ne_zero (coarseGammaRatio_ne_zero_at_wall hd hz)
        (coarseGammaRatio_ne_zero_at_wall hd hz')) hA₀
  have hgeneric : ∀ᶠ z in 𝓝[≠] (0 : ℂ), IsGenericMixedShift c d (if b then z else -z) := by
    cases b
    · exact tendsto_neg_zero_punctured.eventually (eventually_isGenericMixedShift c d)
    · exact eventually_isGenericMixedShift c d
  have hcenter (f : Source b c d) : (U 0 (T 0 f)).val = a 0 • f.val := by
    have hprod : (fun z => (U (-z) (T z f)).val) =ᶠ[𝓝[≠] (0 : ℂ)] (fun z => a z • f.val) := by
      filter_upwards [hgeneric, self_mem_nhdsWithin] with z hg hz₀
      have hz₀' : z ≠ 0 := hz₀
      simp only [hT.2.2 z hz₀', hU.2.2 (-z) (neg_ne_zero.mpr hz₀'), LinearMap.smul_apply,
        map_smul, smul_smul, Submodule.coe_smul, landedMap_opposite b c d z hg f]
      congr 1
      dsimp only [a]
      rw [hAeq z hz₀']
      simp only [shiftedGammaQuotient, div_eq_mul_inv]
      ring
    have houter (w : Source (!b) c d) : IsWeaklyAnalyticAt (fun z => U (-z) w) 0 := by
      intro ℓ
      have hw : AnalyticAt ℂ (fun z => ℓ (U z w)) (-0) := by simpa using hU.1 w ℓ
      exact hw.comp analyticAt_id.neg
    obtain ⟨S, hdim, hS⟩ := hT.2.1 f
    let : FiniteDimensional ℂ S := hdim
    have hleft := (weaklyAnalyticAt_apply (fun z => U (-z)) houter (hT.1 f) S hS).map
      (KF 3 (source (!(!b)) c d)).subtype
    have hright : IsWeaklyAnalyticAt (fun z => a z • f.val) 0 := by
      intro ℓ
      simpa only [map_smul, smul_eq_mul] using
        ha.fun_mul (show AnalyticAt ℂ (fun _ : ℂ => ℓ f.val) 0 from analyticAt_const)
    simpa only [neg_zero, Submodule.subtype_apply] using
      eq_of_weaklyAnalyticAt_eventuallyEq hleft hright
      nhdsWithin_le_nhds hprod
  intro f g hfg
  apply Subtype.ext
  apply smul_right_injective _ ha₀
  change a 0 • f.val = a 0 • g.val
  rw [← hcenter f, ← hcenter g, hfg]

/-- The compact coefficient numerator at the center is the reduced denominator
times the corresponding coefficient of the continued map. -/
theorem IsMixedPairGammaContinuation.reducedNumerator_eq
    {b : Bool} {c : RealCharacterData} {d : ComplexCharacterData}
    {T : ℂ → Source b c d →ₗ[ℂ] Source (!b) c d}
    (hT : IsMixedPairGammaContinuation b c d T) (hd : 0 < d.weight.natAbs)
    (hz : 0 ≤ (relativeExponent b c d).re) (f : Source b c d) (g : Langlands.GeneralLinear 3 ℝ) :
    reducedNumerator b c d f g 0 = reducedDenominator b c d 0 * (T 0 f).val g := by
  obtain ⟨hD₀, hD⟩ := reducedDenominator_spec hd hz
  let D := reducedDenominator b c d
  let E := evalAt (source (!b) c d) g
  let H (z : ℂ) := D z * E (T z f)
  have hDc : ContinuousAt D 0 := (reducedDenominator_differentiable b c d).continuous.continuousAt
  have hH : ContinuousAt H 0 := hDc.mul (hT.1 f E).continuousAt
  have hDn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), D z ≠ 0 :=
    (hDc.eventually_ne hD₀).filter_mono nhdsWithin_le_nhds
  have heq : reducedNumerator b c d f g =ᶠ[𝓝[≠] (0 : ℂ)] H := by
    filter_upwards [hDn, self_mem_nhdsWithin] with z hzD hz₀
    have hz₀' : z ≠ 0 := hz₀
    have hp := pow_ne_zero (poleOrder b c d) hz₀'
    apply mul_left_cancel₀ hp
    dsimp only [H]
    rw [← reducedNumerator_spec hd hz, hT.2.2 z hz₀', LinearMap.smul_apply, map_smul,
      smul_eq_mul, hD z]
    simp only [E, evalAt_apply, landedMap_val]
    dsimp only [D] at hzD ⊢
    field_simp [hp, hzD]
  exact tendsto_nhds_unique_of_eventuallyEq
    (reducedNumerator_differentiable b c d f g).continuous.continuousAt.continuousWithinAt
    hH.continuousWithinAt heq

end Langlands.NormalizedIntertwining.Archimedean.RealMixedPair
