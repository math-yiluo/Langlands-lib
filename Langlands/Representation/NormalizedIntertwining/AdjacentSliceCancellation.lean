import Langlands.Representation.NormalizedIntertwining.AdjacentSliceComparison
import Langlands.Representation.NormalizedIntertwining.CompactChartTranslation
import Langlands.Representation.NormalizedIntertwining.SliceOperatorCancellation

/-! # Cancellation in the actual induced representations on the active slice -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Plancherel Plancherel.UnramifiedOperatorFamily

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} {B B' : BlockShape N} {π : Blocks.{uF, uV} T B} {π' : Blocks.{uF, uV} T B'}

private def compactRestrictionRetraction (π : Blocks.{uF, uV} T B) :
    CompactChart T B π →ₗ[ℂ] induced T B π 0 :=
  (compactRestriction (π := π) (s := 0)).leftInverse

private theorem compactRestrictionRetraction_apply (s : Fin B.length → ℂ)
    (f : induced T B π s) :
    compactRestrictionRetraction π (compactRestriction f) = extendParameterEquiv π s 0 f := by
  have h := compactRestriction_extendParameterEquiv s 0 f
  rw [← h]
  exact (compactRestriction (π := π) (s := 0)).leftInverse_apply_of_inj
    (LinearMap.ker_eq_bot.mpr (compactRestriction_injective 0)) _

namespace RationalFamily

variable {θ : (Unit → ℂ) → Fin B.length → ℂ} {θ' : (Unit → ℂ) → Fin B'.length → ℂ}

/-- The chart numerator carried to the two induced spaces at parameter zero,
using their common compact restrictions. -/
def fixedSliceNumerator (P : RationalFamily π π' θ θ') (χ : ParameterCharacter T Unit) :
    induced T B π 0 →ₗ[ℂ] induced T B' π' 0 :=
  (compactRestrictionRetraction π').comp ((P.chartNumerator χ).comp compactRestriction)

theorem fixedSliceNumerator_polynomial (P : RationalFamily π π' θ θ') :
    letI := T.topology
    IsPolynomialOperatorOn (Set.univ : Set (ParameterCharacter T Unit))
      (fun χ => P.fixedSliceNumerator χ.val) := by
  let := T.topology
  exact (P.chartNumerator_polynomial.precomp compactRestriction).postcomp (compactRestrictionRetraction π')

theorem fixedSliceNumerator_parameterPoint (P : RationalFamily π π' θ θ')
    (z : Unit → ℂ) (v : induced T B π 0) :
    P.fixedSliceNumerator (parameterPoint T z) v =
      extendParameterEquiv π' (θ' z) 0 (P.num z (extendParameterEquiv π 0 (θ z) v)) := by
  change compactRestrictionRetraction π' (P.chartNumerator (parameterPoint T z)
    (compactRestriction v)) = _
  rw [← compactRestriction_extendParameterEquiv 0 (θ z) v, ← P.chart,
    compactRestrictionRetraction_apply]

variable (A : ParameterCharacter T Unit → induced T B π 0 →ₗ[ℂ] induced T B' π' 0)

private def chartFromFixedSlice (χ : ParameterCharacter T Unit) :
    CompactChart T B π →ₗ[ℂ] CompactChart T B' π' :=
  compactRestriction.comp ((A χ).comp (compactRestrictionRetraction π))

private theorem chartFromFixedSlice_polynomial
    (hA : letI := T.topology
      IsPolynomialOperatorOn (Set.univ : Set (ParameterCharacter T Unit)) (fun χ => A χ.val)) :
    letI := T.topology
    IsPolynomialOperatorOn (Set.univ : Set (ParameterCharacter T Unit))
      (fun χ => chartFromFixedSlice A χ.val) := by
  let := T.topology
  exact (hA.precomp (compactRestrictionRetraction π)).postcomp compactRestriction

private def numFromFixedSlice (s : Fin B.length → ℂ) (t : Fin B'.length → ℂ) (z : Unit → ℂ) :
    induced T B π s →ₗ[ℂ] induced T B' π' t :=
  (extendParameterEquiv π' 0 t).toLinearMap.comp
    ((A (parameterPoint T z)).comp (extendParameterEquiv π s 0).toLinearMap)

private theorem numFromFixedSlice_chart (s : Fin B.length → ℂ) (t : Fin B'.length → ℂ)
    (z : Unit → ℂ) (f : induced T B π s) :
    compactRestriction (numFromFixedSlice A s t z f) =
      chartFromFixedSlice A (parameterPoint T z) (compactRestriction f) := by
  change compactRestriction (extendParameterEquiv π' 0 t
    (A (parameterPoint T z) (extendParameterEquiv π s 0 f))) =
    compactRestriction (A (parameterPoint T z) (compactRestrictionRetraction π (compactRestriction f)))
  rw [compactRestriction_extendParameterEquiv, compactRestrictionRetraction_apply]

private theorem numFromFixedSlice_cleared (P : RationalFamily π π' θ θ')
    (d : RegularFunction T Unit) (hdiv : ∀ χ, P.fixedSliceNumerator χ = d.val χ • A χ)
    (z : Unit → ℂ) (f : induced T B π (θ z)) :
    P.num z f = regularEval T d z • numFromFixedSlice A (θ z) (θ' z) z f := by
  let e := extendParameterEquiv π 0 (θ z)
  let e' := extendParameterEquiv π' (θ' z) 0
  have h := DFunLike.congr_fun (hdiv (parameterPoint T z)) (extendParameterEquiv π (θ z) 0 f)
  rw [P.fixedSliceNumerator_parameterPoint] at h
  have he : e (extendParameterEquiv π (θ z) 0 f) = f := e.apply_symm_apply f
  change e' (P.num z (e (extendParameterEquiv π (θ z) 0 f))) = _ at h
  rw [he] at h
  apply compactRestriction_injective (θ' z)
  rw [← compactRestriction_extendParameterEquiv (θ' z) 0 (P.num z f), h, LinearMap.smul_apply]
  simp only [map_smul, numFromFixedSlice_chart]
  change _ = regularEval T d z •
    compactRestriction (A (parameterPoint T z) (compactRestrictionRetraction π (compactRestriction f)))
  rw [compactRestrictionRetraction_apply]
  rfl

variable {i j : Fin B.length}

private abbrev AdjacentSliceFamily (π : Blocks.{uF, uV} T B) (i j : Fin B.length) :=
  RationalFamily π (permutedBlocks (Equiv.swap i j) π) (adjacentSlice i)
    (fun z => permutedParameter (Equiv.swap i j) (adjacentSlice i z))

set_option maxHeartbeats 800000 in
private theorem numFromFixedSlice_commutes (P : AdjacentSliceFamily π i j)
    (d : RegularFunction T Unit) (hd : ∃ χ : ParameterCharacter T Unit, d.val χ ≠ 0)
    (A : ParameterCharacter T Unit → induced T B π 0 →ₗ[ℂ]
      induced T (permutedShape B (Equiv.swap i j)) (permutedBlocks (Equiv.swap i j) π) 0)
    (hA : letI := T.topology
      IsPolynomialOperatorOn (Set.univ : Set (ParameterCharacter T Unit)) (fun χ => A χ.val))
    (hdiv : ∀ χ, P.fixedSliceNumerator χ = d.val χ • A χ)
    (z : Unit → ℂ) (g : GeneralLinear N F.Carrier) (f : induced T B π (adjacentSlice i z)) :
    letI := T.topology
    let s := adjacentSlice i z
    let t := permutedParameter (Equiv.swap i j) s
    numFromFixedSlice A s t z ((induced T B π s).representation g f) =
      (induced T (permutedShape B (Equiv.swap i j)) (permutedBlocks (Equiv.swap i j) π) t).representation
        g (numFromFixedSlice A s t z f) := by
  let := T.topology
  let σ := Equiv.swap i j
  let π' := permutedBlocks σ π
  let s := adjacentSlice i
  let t (w : Unit → ℂ) := permutedParameter σ (s w)
  let L (w : Unit → ℂ) := numFromFixedSlice A (s w) (t w) w
  let C := chartFromFixedSlice A
  let J := pullbackParameterCharacter (adjacentSliceCoordinates T i) (adjacentSliceCoordinates_kernel T i)
  let D (χ : ParameterCharacter T Unit) := compactChartTranslation π (Equiv.refl _) g (J χ)
  let E (χ : ParameterCharacter T Unit) := compactChartTranslation π' σ.symm g (J χ)
  let v := compactRestriction f
  have hl (w : Unit → ℂ) (f' : induced T B π (s w)) :
      C (parameterPoint T w) (D (parameterPoint T w) (compactRestriction f')) =
        compactRestriction (L w ((induced T B π (s w)).representation g f')) := by
    rw [numFromFixedSlice_chart]
    congr 1
    change compactChartTranslation π (Equiv.refl _) g (J (parameterPoint T w)) (compactRestriction f') = _
    rw [show J (parameterPoint T w) = parameterPoint T (s w) from
      pullbackParameterCharacter_adjacentSlice T i w]
    exact compactChartTranslation_parameterPoint π (Equiv.refl _) g (s w) f'
  have hr (w : Unit → ℂ) (f' : induced T B π (s w)) :
      E (parameterPoint T w) (C (parameterPoint T w) (compactRestriction f')) =
        compactRestriction ((induced T (permutedShape B σ) π' (t w)).representation g (L w f')) := by
    rw [← numFromFixedSlice_chart A (s w) (t w) w f']
    change compactChartTranslation π' σ.symm g (J (parameterPoint T w)) (compactRestriction (L w f')) = _
    rw [show J (parameterPoint T w) = parameterPoint T (s w) from
      pullbackParameterCharacter_adjacentSlice T i w]
    exact compactChartTranslation_parameterPoint π' σ.symm g (s w) (L w f')
  have hD : IsPolynomialOperatorOn Set.univ (fun χ => D χ.val) :=
    isPolynomialOperatorOn_pullbackParameter _ _ (compactChartTranslation_polynomial π (Equiv.refl _) g)
  have hE : IsPolynomialOperatorOn Set.univ (fun χ => E χ.val) :=
    isPolynomialOperatorOn_pullbackParameter _ _ (compactChartTranslation_polynomial π' σ.symm g)
  have hC : IsPolynomialOperatorOn Set.univ (fun χ => C χ.val) := chartFromFixedSlice_polynomial A hA
  have hdense : Dense {χ : (Set.univ : Set (ParameterCharacter T Unit)) | d.val χ.val ≠ 0} :=
    (dense_sliceRegular_ne_zero T d hd).preimage isOpen_univ.isOpenEmbedding_subtypeVal.isOpenMap
  have he := polynomial_eq_of_regular_smul_eq d hdense (hC.apply (hD v)) (hE.apply (hC v)) ?_
  · have hh := congrFun he (⟨parameterPoint T z, trivial⟩ : (Set.univ : Set (ParameterCharacter T Unit)))
    change C (parameterPoint T z) (D (parameterPoint T z) (compactRestriction f)) =
      E (parameterPoint T z) (C (parameterPoint T z) (compactRestriction f)) at hh
    rw [hl, hr] at hh
    exact compactRestriction_injective (t z) hh
  · intro χ
    obtain ⟨w, hw⟩ := slice_parameterPoint_surjective T χ.val
    change d.val χ.val • C χ.val (D χ.val v) = d.val χ.val • E χ.val (C χ.val v)
    let f' := extendParameter f (s w)
    have hv : compactRestriction f' = v := compactRestriction_extendParameter f (s w)
    rw [← hw, ← hv, hl, hr]
    have hi := congrArg compactRestriction
      (Representation.IntertwiningMap.isIntertwining _ _ (P.num w) g f')
    simpa only [numFromFixedSlice_cleared A P d hdiv, map_smul, regularEval, s, t, σ, π', L] using hi

/-- Cancel a single factor from an adjacent slice presentation when every scalar
test of its fixed-space numerator has a cleared bound on a dense set of unitary
characters. The quotient numerator intertwines at every complex parameter. -/
theorem exists_cancelledAdjacentSlice (P : AdjacentSliceFamily π i j)
    (D : Set Circle) (hD : Dense D)
    (hbound : ∀ (v : induced T B π 0)
      (ℓ : induced T (permutedShape B (Equiv.swap i j)) (permutedBlocks (Equiv.swap i j) π) 0 →ₗ[ℂ] ℂ),
      ∃ c : ℝ, ∀ z ∈ D,
        ‖ℓ (P.fixedSliceNumerator (sliceUnitaryPoint T z) v)‖ ≤ c * ‖P.den.val (sliceUnitaryPoint T z)‖) :
    ∃ (d : RegularFunction T Unit) (Q : AdjacentSliceFamily π i j),
      P.den = d * Q.den ∧
      (∀ z, P.num z = regularEval T d z • Q.num z) ∧
      ∀ z : Unit → ℂ, (z ()).re = 0 → Q.IsRegularAt z := by
  let := T.topology
  have hb : ∃ χ : ParameterCharacter T Unit, P.den.val χ ≠ 0 := by
    obtain ⟨z, hz⟩ := P.den_ne_zero
    exact ⟨parameterPoint T z, hz⟩
  obtain ⟨d, b₀, A, hden, hA, hdivide, hb₀⟩ := exists_sliceOperatorQuotient T P.den hb
    P.fixedSliceNumerator P.fixedSliceNumerator_polynomial D hD hbound
  have hd : ∃ χ : ParameterCharacter T Unit, d.val χ ≠ 0 := by
    obtain ⟨z, hz⟩ := P.den_ne_zero
    refine ⟨parameterPoint T z, fun he => hz ?_⟩
    change P.den.val (parameterPoint T z) = 0
    rw [hden]
    change d.val (parameterPoint T z) * b₀.val (parameterPoint T z) = 0
    rw [he, zero_mul]
  let σ := Equiv.swap i j
  let s := adjacentSlice i
  let t (z : Unit → ℂ) := permutedParameter σ (s z)
  have hreg (z : Unit → ℂ) (hz : (z ()).re = 0) : regularEval T b₀ z ≠ 0 :=
    hb₀ (parameterPoint T z) (norm_sliceCharacterCoordinate_of_re_eq_zero T z hz)
  let Q : AdjacentSliceFamily π i j :=
    { den := b₀
      den_ne_zero := ⟨0, hreg 0 rfl⟩
      chartNumerator := chartFromFixedSlice A
      chartNumerator_polynomial := chartFromFixedSlice_polynomial A hA
      num := fun z => (numFromFixedSlice A (s z) (t z) z).intertwiningMap_of_isIntertwiningMap _ _
        (numFromFixedSlice_commutes P d hd A hA hdivide z)
      chart := fun z f => numFromFixedSlice_chart A (s z) (t z) z f }
  refine ⟨d, Q, hden, ?_, hreg⟩
  intro z
  ext f
  exact numFromFixedSlice_cleared A P d hdivide z f

end RationalFamily

end Langlands.NormalizedIntertwining
