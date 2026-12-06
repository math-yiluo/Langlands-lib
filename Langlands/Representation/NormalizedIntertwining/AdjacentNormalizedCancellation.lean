import Langlands.Representation.NormalizedIntertwining.AdjacentSliceCancellation
import Langlands.Representation.NormalizedIntertwining.AdjacentNormalizedSlice

/-! # Cancellation in the normalized adjacent intertwining family -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory Plancherel Plancherel.UnramifiedOperatorFamily
open scoped Polynomial

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {N : ℕ} {B : BlockShape N} {π : Blocks.{uF, uV} T B} {i j : Fin B.length}

namespace RationalFamily

private abbrev FullFamily (π : Blocks.{uF, uV} T B) (i j : Fin B.length) :=
  RationalFamily π (permutedBlocks (Equiv.swap i j) π) id (permutedParameter (Equiv.swap i j))

private abbrev SliceFamily (π : Blocks.{uF, uV} T B) (i j : Fin B.length) :=
  RationalFamily π (permutedBlocks (Equiv.swap i j) π) (adjacentSlice i)
    (fun z => permutedParameter (Equiv.swap i j) (adjacentSlice i z))

variable {L : Fin B.length → Fin B.length → ℂ[X]} {e : Fin B.length → Fin B.length → ℂˣ × ℤ}

/-- On the active line, evaluation of the restricted denominator is evaluation
of the original denominator at the included parameter. -/
theorem adjacentSliceRestriction_denAt (P : FullFamily π i j)
    (h : ∃ z, P.IsRegularAt (adjacentSlice i z)) (z : Unit → ℂ) :
    (P.adjacentSliceRestriction h).denAt z = P.denAt (adjacentSlice i z) := by
  simp only [denAt, adjacentSliceRestriction, regularEval, pullbackRegularParameter_apply,
    pullbackParameterCharacter_adjacentSlice]

set_option maxHeartbeats 800000 in
private theorem adjacentSliceNormalization_iff_fixed (P : SliceFamily π i j)
    (P₀ : FullFamily π i j) (hij : j.val = i.val + 1)
    (h₀ : ∃ z, P₀.IsRegularAt (adjacentSlice i z)) :
    P.IsAdjacentSliceNormalization P₀ L e ↔
      ∀ (χ : ParameterCharacter T Unit) (v : induced T B π 0),
        (sliceNormalizingNumerator T (L i j) * (P₀.adjacentSliceRestriction h₀).den).val χ •
            P.fixedSliceNumerator χ v =
          (P.den * sliceNormalizingDenominator T (L i j) (e i j)).val χ •
            (P₀.adjacentSliceRestriction h₀).fixedSliceNumerator χ v := by
  let := T.topology
  have hne : i ≠ j := by
    intro h
    subst j
    omega
  have hdiff (z : Unit → ℂ) : adjacentSlice i z i - adjacentSlice i z j = z () :=
    congrFun (adjacentDifference_slice hne z) ()
  have hn (z : Unit → ℂ) : regularEval T (sliceNormalizingNumerator T (L i j)) z =
      normalizingNumerator T (Equiv.swap i j) L (adjacentSlice i z) := by
    rw [regularEval_sliceNormalizingNumerator, normalizingNumerator_adjacentSwap T hij.symm, hdiff]
  have hd (z : Unit → ℂ) : regularEval T (sliceNormalizingDenominator T (L i j) (e i j)) z =
      normalizingDenominator T (Equiv.swap i j) L e (adjacentSlice i z) := by
    rw [regularEval_sliceNormalizingDenominator, normalizingDenominator_adjacentSwap T hij.symm, hdiff]
  have hpoint (z : Unit → ℂ) (v : induced T B π 0) :
      (sliceNormalizingNumerator T (L i j) * (P₀.adjacentSliceRestriction h₀).den).val
            (parameterPoint T z) • P.fixedSliceNumerator (parameterPoint T z) v =
          (P.den * sliceNormalizingDenominator T (L i j) (e i j)).val (parameterPoint T z) •
            (P₀.adjacentSliceRestriction h₀).fixedSliceNumerator (parameterPoint T z) v ↔
        let s := adjacentSlice i z
        let f := extendParameterEquiv π 0 s v
        (normalizingNumerator T (Equiv.swap i j) L s * P₀.denAt s) • P.num z f =
          (P.denAt z * normalizingDenominator T (Equiv.swap i j) L e s) • P₀.num s f := by
    rw [fixedSliceNumerator_parameterPoint, fixedSliceNumerator_parameterPoint]
    let s := adjacentSlice i z
    let f := extendParameterEquiv π 0 s v
    let E := extendParameterEquiv (permutedBlocks (Equiv.swap i j) π)
      (permutedParameter (Equiv.swap i j) s) 0
    change (regularEval T (sliceNormalizingNumerator T (L i j)) z *
        (P₀.adjacentSliceRestriction h₀).denAt z) • E (P.num z f) =
        (P.denAt z * regularEval T (sliceNormalizingDenominator T (L i j) (e i j)) z) •
          E (P₀.num s f) ↔ _
    rw [hn, hd, adjacentSliceRestriction_denAt]
    let a := normalizingNumerator T (Equiv.swap i j) L s * P₀.denAt s
    let b := P.denAt z * normalizingDenominator T (Equiv.swap i j) L e s
    change a • E (P.num z f) = b • E (P₀.num s f) ↔ a • P.num z f = b • P₀.num s f
    rw [← map_smul E a (P.num z f), ← map_smul E b (P₀.num s f)]
    exact E.injective.eq_iff
  constructor
  · intro h χ v
    obtain ⟨z, rfl⟩ := slice_parameterPoint_surjective T χ
    exact (hpoint z v).2 (congrArg (fun A => A (extendParameterEquiv π 0 (adjacentSlice i z) v)) (h z))
  · intro h z
    dsimp only
    ext f
    obtain ⟨v, rfl⟩ := (extendParameterEquiv π 0 (adjacentSlice i z)).surjective f
    exact (hpoint z v).1 (h (parameterPoint T z) v)

/-- Dividing both entries of a slice presentation by the same regular factor preserves
the everywhere-cleared normalization identity. -/
theorem isAdjacentSliceNormalization_of_cancel (P Q : SliceFamily π i j)
    (P₀ : FullFamily π i j) (hij : j.val = i.val + 1)
    (h₀ : ∃ z, P₀.IsRegularAt (adjacentSlice i z))
    (hP : P.IsAdjacentSliceNormalization P₀ L e) (d : RegularFunction T Unit)
    (hden : P.den = d * Q.den) (hnum : ∀ z, P.num z = regularEval T d z • Q.num z) :
    Q.IsAdjacentSliceNormalization P₀ L e := by
  let := T.topology
  have hold := (adjacentSliceNormalization_iff_fixed P P₀ hij h₀).1 hP
  apply (adjacentSliceNormalization_iff_fixed Q P₀ hij h₀).2
  intro χ v
  let a := sliceNormalizingNumerator T (L i j) * (P₀.adjacentSliceRestriction h₀).den
  let b := sliceNormalizingDenominator T (L i j) (e i j)
  have hfixed (η : ParameterCharacter T Unit) :
      P.fixedSliceNumerator η v = d.val η • Q.fixedSliceNumerator η v := by
    obtain ⟨z, rfl⟩ := slice_parameterPoint_surjective T η
    rw [fixedSliceNumerator_parameterPoint, fixedSliceNumerator_parameterPoint, hnum,
      Representation.IntertwiningMap.smul_apply, map_smul]
    rfl
  have hd : ∃ η : ParameterCharacter T Unit, d.val η ≠ 0 := by
    obtain ⟨z, hz⟩ := P.den_ne_zero
    change P.den.val (parameterPoint T z) ≠ 0 at hz
    rw [hden] at hz
    exact ⟨parameterPoint T z, (mul_ne_zero_iff.mp hz).1⟩
  have hdense : Dense {η : (Set.univ : Set (ParameterCharacter T Unit)) | d.val η.val ≠ 0} :=
    (dense_sliceRegular_ne_zero T d hd).preimage isOpen_univ.isOpenEmbedding_subtypeVal.isOpenMap
  have he := polynomial_eq_of_regular_smul_eq d hdense
    ((Q.fixedSliceNumerator_polynomial v).regular_smul a)
    (((P₀.adjacentSliceRestriction h₀).fixedSliceNumerator_polynomial v).regular_smul (Q.den * b))
    (fun η => by
      have h := hold η.val v
      rw [hfixed, hden] at h
      change d.val η.val • (a.val η.val • _) = d.val η.val • ((Q.den * b).val η.val • _)
      rw [smul_comm (d.val η.val) (a.val η.val)]
      change a.val η.val • (d.val η.val • _) = ((d * Q.den) * b).val η.val • _ at h
      simpa only [Subalgebra.coe_mul, Pi.mul_apply, smul_smul, mul_assoc] using h)
  exact congrFun he ⟨χ, Set.mem_univ _⟩

/-- Each scalar linear test of the fixed-space numerator is bounded by a
constant times the absolute value of the denominator on the chosen circle points. -/
def HasBoundedSliceTestsOn (P : SliceFamily π i j) (D : Set Circle) : Prop :=
  ∀ (v : induced T B π 0)
    (ℓ : induced T (permutedShape B (Equiv.swap i j)) (permutedBlocks (Equiv.swap i j) π) 0 →ₗ[ℂ] ℂ),
    ∃ c : ℝ, ∀ z ∈ D,
      ‖ℓ (P.fixedSliceNumerator (sliceUnitaryPoint T z) v)‖ ≤ c * ‖P.den.val (sliceUnitaryPoint T z)‖

/-- Cleared scalar bounds on a dense subset of the unit circle give a normalized
presentation regular wherever the two exchanged block parameters have equal real parts. -/
theorem exists_adjacentRegularPresentation_of_sliceBounds [MeasurableSpace F.Carrier]
    {μ : Measure F.Carrier} (hBorel : letI := T.topology; BorelSpace F.Carrier)
    (P : SliceFamily π i j) (P₀ : FullFamily π i j) (hij : j.val = i.val + 1)
    (h₀ : IsUnnormalizedPresentation μ (Equiv.swap i j) π P₀)
    (hL : L i j ≠ 0) (hP : P.IsAdjacentSliceNormalization P₀ L e)
    (D : Set Circle) (hD : Dense D) (hbound : P.HasBoundedSliceTestsOn D) :
    ∃ R : FullFamily π i j,
      (∀ s, (normalizingNumerator T (Equiv.swap i j) L s * P₀.denAt s) • R.num s =
        (R.denAt s * normalizingDenominator T (Equiv.swap i j) L e s) • P₀.num s) ∧
      ∀ s, (s i).re = (s j).re → R.IsRegularAt s := by
  obtain ⟨d, Q, hden, hnum, hreg⟩ := P.exists_cancelledAdjacentSlice D hD hbound
  have hQ := P.isAdjacentSliceNormalization_of_cancel Q P₀ hij
    (P₀.exists_isRegularAt_adjacentSlice hij h₀) hP d hden hnum
  refine ⟨Q.adjacentNormalizedSlicePullback P₀ hBorel hij h₀ hL hQ,
    Q.adjacentNormalizedSlicePullback_cleared P₀ hBorel hij h₀ hL hQ, fun s hs => ?_⟩
  rw [IsRegularAt, adjacentNormalizedSlicePullback_denAt]
  exact hreg _ (by simp [adjacentDifference, Complex.sub_re, hs])

end RationalFamily

end Langlands.NormalizedIntertwining
