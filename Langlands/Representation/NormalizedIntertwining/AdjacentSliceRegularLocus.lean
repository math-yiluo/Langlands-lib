import Langlands.Representation.NormalizedIntertwining.SliceOperatorCancellation

/-! # Common regular points on the unitary adjacent slice -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis MeasureTheory Plancherel Plancherel.UnramifiedOperatorFamily
open scoped Polynomial

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

/-- Points of the unit circle at which a regular scalar of the active slice is nonzero. -/
def sliceRegularCircleLocus (b : RegularFunction T Unit) : Set Circle :=
  {w | b.val (sliceUnitaryPoint T w) ≠ 0}

theorem isOpen_dense_sliceRegularCircleLocus (b : RegularFunction T Unit)
    (hb : ∃ χ : ParameterCharacter T Unit, b.val χ ≠ 0) :
    IsOpen (sliceRegularCircleLocus T b) ∧ Dense (sliceRegularCircleLocus T b) := by
  obtain ⟨n, r, hr⟩ := exists_slicePolynomial T b
  obtain ⟨χ, hχ⟩ := hb
  have hr' : r ≠ 0 := by
    intro h
    have hv := hr χ
    rw [h, Polynomial.eval_zero] at hv
    exact (mul_ne_zero hχ (pow_ne_zero _ (sliceCharacterCoordinate T χ).ne_zero)) hv.symm
  have heq : sliceRegularCircleLocus T b = {w : Circle | r.eval (w : ℂ) ≠ 0} := by
    ext w
    have hw := hr (sliceUnitaryPoint T w)
    rw [sliceCharacterCoordinate_sliceUnitaryPoint] at hw
    change r.eval (w : ℂ) = b.val (sliceUnitaryPoint T w) * ((w.toUnits : ℂˣ) : ℂ) ^ n at hw
    change b.val (sliceUnitaryPoint T w) ≠ 0 ↔ r.eval (w : ℂ) ≠ 0
    rw [hw, mul_ne_zero_iff]
    exact (and_iff_left (pow_ne_zero _ w.toUnits.ne_zero)).symm
  rw [heq]
  exact ⟨isOpen_ne_fun (r.continuous.comp continuous_subtype_val) continuous_const,
    dense_unitCircle_polynomial_ne_zero r hr'⟩

variable {T}

/-- The exchange of the active coordinates carries the first slice onto the second. -/
theorem permutedParameter_adjacentSlice_swap {N : ℕ} {B : BlockShape N}
    (i j : Fin B.length) (z : Unit → ℂ) :
    permutedParameter (B := B) (Equiv.swap i j) (adjacentSlice i z) = adjacentSlice j z := by
  change (fun k : Fin B.length => adjacentSlice i z ((Equiv.swap i j).symm k)) =
    adjacentSlice j z
  funext k
  simp only [adjacentSlice, Equiv.symm_apply_eq, Equiv.swap_apply_left]

variable {N : ℕ} {B : BlockShape N} {π : Blocks.{uF, uV} T B} {i j : Fin B.length}

namespace RationalFamily

private abbrev ForwardFamily (π : Blocks.{uF, uV} T B) (i j : Fin B.length) :=
  RationalFamily π (permutedBlocks (Equiv.swap i j) π) id (permutedParameter (Equiv.swap i j))

private abbrev ReverseFamily (π : Blocks.{uF, uV} T B) (i j : Fin B.length) :=
  ForwardFamily (B := permutedShape B (Equiv.swap i j)) (permutedBlocks (Equiv.swap i j) π) i j

/-- The circle locus where both presentations are regular, using the permuted parameter
for the reverse presentation. -/
def commonAdjacentSliceRegularLocus (P : ForwardFamily π i j) (Q : ReverseFamily π i j) :
    Set Circle :=
  sliceRegularCircleLocus T (pullbackRegularParameter (adjacentSliceCoordinates T i)
    (adjacentSliceCoordinates_kernel T i) P.den) ∩
  sliceRegularCircleLocus T (pullbackRegularParameter (ι := Fin B.length) (adjacentSliceCoordinates T j)
    (adjacentSliceCoordinates_kernel T j) Q.den)

theorem mem_commonAdjacentSliceRegularLocus_iff (P : ForwardFamily π i j)
    (Q : ReverseFamily π i j) (w : Circle) (z : Unit → ℂ)
    (hz : parameterPoint T z = sliceUnitaryPoint T w) :
    w ∈ P.commonAdjacentSliceRegularLocus Q ↔
      P.IsRegularAt (adjacentSlice i z) ∧
      Q.IsRegularAt (permutedParameter (Equiv.swap i j) (adjacentSlice i z)) := by
  rw [permutedParameter_adjacentSlice_swap (B := B)]
  simp only [commonAdjacentSliceRegularLocus, sliceRegularCircleLocus, Set.mem_inter_iff,
    Set.mem_ofPred_eq, ← hz, IsRegularAt, denAt, regularEval, pullbackRegularParameter_apply,
    pullbackParameterCharacter_adjacentSlice]
  have hQ := congrArg (fun χ : ParameterCharacter T (Fin B.length) => Q.den.val χ)
    (pullbackParameterCharacter_adjacentSlice (T := T) j z)
  exact and_congr_right (fun _ => iff_of_eq (congrArg (· ≠ (0 : ℂ)) hQ))

theorem dense_commonAdjacentSliceRegularLocus (P : ForwardFamily π i j)
    (Q : ReverseFamily π i j) (hP : ∃ z, P.IsRegularAt (adjacentSlice i z))
    (hQ : ∃ z, Q.IsRegularAt (adjacentSlice j z)) :
    Dense (P.commonAdjacentSliceRegularLocus Q) := by
  have hex (k : Fin B.length) (b : RegularFunction T (Fin B.length))
      (h : ∃ z, regularEval T b (adjacentSlice k z) ≠ 0) :
      ∃ χ, (pullbackRegularParameter (adjacentSliceCoordinates T k)
        (adjacentSliceCoordinates_kernel T k) b).val χ ≠ 0 := by
    obtain ⟨z, hz⟩ := h
    refine ⟨parameterPoint T z, ?_⟩
    simpa only [regularEval, pullbackRegularParameter_apply,
      pullbackParameterCharacter_adjacentSlice] using hz
  obtain ⟨ho, hd⟩ := isOpen_dense_sliceRegularCircleLocus T _ (hex i P.den hP)
  exact hd.inter_of_isOpen_left (isOpen_dense_sliceRegularCircleLocus T _ (hex j Q.den hQ)).2 ho

set_option maxHeartbeats 600000 in
/-- The normalized presentation also has a regular point when the variable is placed in the
second exchanged coordinate. This is the slice used for the reverse exchange. -/
theorem exists_isRegularAt_adjacentNormalization_secondSlice [MeasurableSpace F.Carrier]
    {μ : Measure F.Carrier} (P₀ : ForwardFamily π i j) (hij : j.val = i.val + 1)
    (hP : IsUnnormalizedPresentation μ (Equiv.swap i j) π P₀)
    {L : Fin B.length → Fin B.length → ℂ[X]} (hL : L i j ≠ 0)
    (e : Fin B.length → Fin B.length → ℂˣ × ℤ) :
    ∃ z, (P₀.adjacentNormalization hij hP hL e).IsRegularAt (adjacentSlice j z) := by
  have hconv := hP
  obtain ⟨c, hc⟩ := hconv
  obtain ⟨_, ⟨x, hx, rfl⟩, hroot⟩ :=
    ((RankinSelberg.infinite_spectralPoints_on_right T.residueCardinality_gt_one (1 + c)).sdiff
      (Polynomial.finite_setOfPred_isRoot hL)).nonempty
  let z : Unit → ℂ := fun _ => -((x - 1 : ℝ) : ℂ)
  let s := adjacentSlice j z
  have hne : i ≠ j := by
    intro heq
    rw [heq] at hij
    omega
  have hdiff : s i - s j = ((x - 1 : ℝ) : ℂ) := by
    simp only [s, adjacentSlice, hne, ite_false, ite_true, z, zero_sub, neg_neg]
  have hs : c < (s i - s j).re := by
    rw [hdiff]
    change c < x - 1
    change 1 + c < x at hx
    linarith
  have hshift : (s i - s j) + 1 = (x : ℂ) := by
    rw [hdiff]
    push_cast
    ring
  refine ⟨z, ?_⟩
  change (P₀.adjacentNormalization hij hP hL e).denAt s ≠ 0
  rw [P₀.adjacentNormalization_denAt hij hP hL e]
  refine mul_ne_zero ?_ (hc s ?_).1
  · rw [normalizingNumerator_adjacentSwap T hij.symm, pairNormalizingNumerator,
      ← RankinSelberg.spectralPoint_add T.residueCardinality_gt_one, hshift]
    exact hroot
  · rw [permutationInversions_adjacentSwap hij.symm]
    intro ij hmem
    obtain rfl := Finset.mem_singleton.mp hmem
    exact hs

end RationalFamily

end Langlands.NormalizedIntertwining
