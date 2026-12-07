import Langlands.Representation.NormalizedIntertwining.AdjacentNormalizedCancellation

/-! # Cancellation of an adjacent slice at a single point -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Plancherel Plancherel.UnramifiedOperatorFamily
open scoped LaurentPolynomial Polynomial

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

/-- Rational families for the transposition `(i j)` on the one-dimensional slice whose
parameter is `z` at `i` and `0` elsewhere. -/
abbrev AdjacentSliceFamily (π : Blocks.{uF, uV} T B) (i j : Fin B.length) :=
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

/-- A polynomial quotient of the fixed-space numerator of an adjacent slice
presentation by a factor of its denominator gives a slice presentation with the
complementary denominator. -/
theorem exists_quotientAdjacentSlice (P : AdjacentSliceFamily π i j)
    (d b₀ : RegularFunction T Unit) (hden : P.den = d * b₀)
    (A : ParameterCharacter T Unit → induced T B π 0 →ₗ[ℂ]
      induced T (permutedShape B (Equiv.swap i j)) (permutedBlocks (Equiv.swap i j) π) 0)
    (hA : letI := T.topology
      IsPolynomialOperatorOn (Set.univ : Set (ParameterCharacter T Unit)) (fun χ => A χ.val))
    (hdiv : ∀ χ, P.fixedSliceNumerator χ = d.val χ • A χ) :
    ∃ Q : AdjacentSliceFamily π i j, Q.den = b₀ ∧
      ∀ z, P.num z = regularEval T d z • Q.num z := by
  let := T.topology
  obtain ⟨z₁, hz₁⟩ := P.den_ne_zero
  change P.den.val (parameterPoint T z₁) ≠ 0 at hz₁
  rw [hden] at hz₁
  obtain ⟨hd₁, hb₁⟩ := mul_ne_zero_iff.mp hz₁
  have hd : ∃ χ : ParameterCharacter T Unit, d.val χ ≠ 0 := ⟨parameterPoint T z₁, hd₁⟩
  let σ := Equiv.swap i j
  let s := adjacentSlice i
  let t (z : Unit → ℂ) := permutedParameter σ (s z)
  let Q : AdjacentSliceFamily π i j :=
    { den := b₀
      den_ne_zero := ⟨z₁, hb₁⟩
      chartNumerator := chartFromFixedSlice A
      chartNumerator_polynomial := chartFromFixedSlice_polynomial A hA
      num := fun z => (numFromFixedSlice A (s z) (t z) z).intertwiningMap_of_isIntertwiningMap _ _
        (numFromFixedSlice_commutes P d hd A hA hdiv z)
      chart := fun z f => numFromFixedSlice_chart A (s z) (t z) z f }
  refine ⟨Q, rfl, fun z => ?_⟩
  ext f
  exact numFromFixedSlice_cleared A P d hdiv z f

end RationalFamily

section RootFactor

variable (T)

private def shiftedSlicePolynomial (n : ℕ) (r : ℂ[X]) : RegularFunction T Unit :=
  sliceLaurentEval T (r.toLaurent * LaurentPolynomial.T (-(n : ℤ)))

private theorem shiftedSlicePolynomial_val (n : ℕ) (r : ℂ[X]) (χ : ParameterCharacter T Unit) :
    (shiftedSlicePolynomial T n r).val χ =
      r.eval (sliceCharacterCoordinate T χ : ℂ) *
        (sliceCharacterCoordinate T χ : ℂ) ^ (-(n : ℤ)) := by
  let := T.topology
  rw [shiftedSlicePolynomial, map_mul]
  change (sliceLaurentEval T r.toLaurent).val χ *
    (sliceLaurentEval T (LaurentPolynomial.T (-(n : ℤ)))).val χ = _
  rw [sliceLaurentEval_toLaurent, sliceLaurentEval_apply T (LaurentPolynomial.T _) χ,
    LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val]

/-- The regular function `χ ↦ c(χ) - c₀` of the slice coordinate `c(χ)`. -/
private def sliceRootFactor (c : ℂ) : RegularFunction T Unit :=
  sliceLaurentEval T (Polynomial.X - Polynomial.C c).toLaurent

private theorem sliceRootFactor_val (c : ℂ) (χ : ParameterCharacter T Unit) :
    (sliceRootFactor T c).val χ = (sliceCharacterCoordinate T χ : ℂ) - c := by
  rw [sliceRootFactor, sliceLaurentEval_toLaurent]
  simp

private theorem shift_cancel (n : ℕ) (χ : ParameterCharacter T Unit) (x : ℂ) :
    x * (sliceCharacterCoordinate T χ : ℂ) ^ (-(n : ℤ)) *
      (sliceCharacterCoordinate T χ : ℂ) ^ n = x := by
  rw [mul_assoc, ← zpow_natCast (sliceCharacterCoordinate T χ : ℂ),
    ← zpow_add₀ (sliceCharacterCoordinate T χ).ne_zero, neg_add_cancel, zpow_zero, mul_one]

/-- A regular function on the slice vanishing at `χ₀` is the product of the
coordinate factor `c(χ) - c(χ₀)` with a regular function. The polynomial
recording it loses the corresponding linear factor. -/
private theorem exists_sliceRootQuotient (b : RegularFunction T Unit) (n : ℕ) (r : ℂ[X])
    (hr : ∀ χ : ParameterCharacter T Unit,
      r.eval (sliceCharacterCoordinate T χ : ℂ) = b.val χ * (sliceCharacterCoordinate T χ : ℂ) ^ n)
    (χ₀ : ParameterCharacter T Unit) (hb : b.val χ₀ = 0) :
    r = (Polynomial.X - Polynomial.C (sliceCharacterCoordinate T χ₀ : ℂ)) *
        (r /ₘ (Polynomial.X - Polynomial.C (sliceCharacterCoordinate T χ₀ : ℂ))) ∧
      b = sliceRootFactor T (sliceCharacterCoordinate T χ₀ : ℂ) *
        shiftedSlicePolynomial T n
          (r /ₘ (Polynomial.X - Polynomial.C (sliceCharacterCoordinate T χ₀ : ℂ))) ∧
      ∀ χ : ParameterCharacter T Unit,
        (r /ₘ (Polynomial.X - Polynomial.C (sliceCharacterCoordinate T χ₀ : ℂ))).eval
            (sliceCharacterCoordinate T χ : ℂ) =
          (shiftedSlicePolynomial T n
            (r /ₘ (Polynomial.X - Polynomial.C (sliceCharacterCoordinate T χ₀ : ℂ)))).val χ *
            (sliceCharacterCoordinate T χ : ℂ) ^ n := by
  set c := (sliceCharacterCoordinate T χ₀ : ℂ)
  set r₀ := r /ₘ (Polynomial.X - Polynomial.C c)
  have hroot : r.IsRoot c := by
    change r.eval c = 0
    rw [hr, hb, zero_mul]
  have hfac : r = (Polynomial.X - Polynomial.C c) * r₀ :=
    (Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hroot).symm
  refine ⟨hfac, ?_, fun χ => ?_⟩
  · apply Subtype.ext
    funext χ
    change b.val χ = (sliceRootFactor T c).val χ * (shiftedSlicePolynomial T n r₀).val χ
    rw [sliceRootFactor_val, shiftedSlicePolynomial_val]
    have h := congrArg (· * (sliceCharacterCoordinate T χ : ℂ) ^ (-(n : ℤ))) (hr χ)
    rw [mul_assoc, ← zpow_natCast (sliceCharacterCoordinate T χ : ℂ),
      ← zpow_add₀ (sliceCharacterCoordinate T χ).ne_zero, add_neg_cancel, zpow_zero, mul_one,
      hfac, Polynomial.eval_mul] at h
    rw [← h, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, mul_assoc]
  · rw [shiftedSlicePolynomial_val, shift_cancel]

end RootFactor

namespace RationalFamily

variable {i j : Fin B.length}
  {L : Fin B.length → Fin B.length → ℂ[X]} {e : Fin B.length → Fin B.length → ℂˣ × ℤ}

set_option maxHeartbeats 800000 in
/-- Suppose that every normalized slice presentation whose denominator vanishes at `z₀`
has vanishing numerator at `z₀`. Then cancelling linear factors of the slice coordinate
one at a time gives a normalized slice presentation regular at `z₀`. -/
theorem exists_regularAdjacentSlice_of_vanishing
    (P₀ : RationalFamily π (permutedBlocks (Equiv.swap i j) π) id
      (permutedParameter (Equiv.swap i j)))
    (hij : j.val = i.val + 1) (h₀ : ∃ z, P₀.IsRegularAt (adjacentSlice i z)) (z₀ : Unit → ℂ)
    (hvan : ∀ P : AdjacentSliceFamily π i j, P.IsAdjacentSliceNormalization P₀ L e →
      P.denAt z₀ = 0 → ∀ f, P.num z₀ f = 0)
    (P : AdjacentSliceFamily π i j) (hP : P.IsAdjacentSliceNormalization P₀ L e) :
    ∃ Q : AdjacentSliceFamily π i j, Q.IsAdjacentSliceNormalization P₀ L e ∧ Q.IsRegularAt z₀ := by
  let := T.topology
  suffices h : ∀ (k : ℕ) (P : AdjacentSliceFamily π i j),
      P.IsAdjacentSliceNormalization P₀ L e → ∀ (n : ℕ) (r : ℂ[X]),
      (∀ χ : ParameterCharacter T Unit, r.eval (sliceCharacterCoordinate T χ : ℂ) =
        P.den.val χ * (sliceCharacterCoordinate T χ : ℂ) ^ n) → r.natDegree = k →
      ∃ Q : AdjacentSliceFamily π i j, Q.IsAdjacentSliceNormalization P₀ L e ∧
        Q.IsRegularAt z₀ by
    obtain ⟨n, r, hr⟩ := exists_slicePolynomial T P.den
    exact h _ P hP n r hr rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro P hP n r hr hk
  by_cases hreg : P.IsRegularAt z₀
  · exact ⟨P, hP, hreg⟩
  have hz : P.denAt z₀ = 0 := not_not.mp hreg
  have hnum := hvan P hP hz
  let χ₀ := parameterPoint T z₀
  set c := (sliceCharacterCoordinate T χ₀ : ℂ) with hc
  obtain ⟨hfac, hden, hr₀⟩ := exists_sliceRootQuotient T P.den n r hr χ₀ hz
  set r₀ := r /ₘ (Polynomial.X - Polynomial.C c)
  let d := sliceRootFactor T c
  let b₀ := shiftedSlicePolynomial T n r₀
  obtain ⟨z₁, hz₁⟩ := P.den_ne_zero
  change P.den.val (parameterPoint T z₁) ≠ 0 at hz₁
  have hr0 : r ≠ 0 := by
    intro h
    have hv := hr (parameterPoint T z₁)
    rw [h, Polynomial.eval_zero] at hv
    exact (mul_ne_zero hz₁ (pow_ne_zero _ (sliceCharacterCoordinate T _).ne_zero)) hv.symm
  have hr₀0 : r₀ ≠ 0 := by
    intro h
    rw [h, mul_zero] at hfac
    exact hr0 hfac
  have hdeg : r₀.natDegree < k := by
    rw [← hk, hfac, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero c) hr₀0,
      Polynomial.natDegree_X_sub_C]
    omega
  have hd₁ : d.val (parameterPoint T z₁) ≠ 0 := by
    rw [hden] at hz₁
    exact (mul_ne_zero_iff.mp hz₁).1
  have hd : Dense {χ : (Set.univ : Set (ParameterCharacter T Unit)) | d.val χ.val ≠ 0} :=
    (dense_sliceRegular_ne_zero T d ⟨_, hd₁⟩).preimage
      isOpen_univ.isOpenEmbedding_subtypeVal.isOpenMap
  have hA := P.fixedSliceNumerator_polynomial
  have hA₀ (v : induced T B π 0) : P.fixedSliceNumerator χ₀ v = 0 := by
    change P.fixedSliceNumerator (parameterPoint T z₀) v = 0
    rw [fixedSliceNumerator_parameterPoint, hnum, map_zero]
  have htest (v : induced T B π 0)
      (ℓ : induced T (permutedShape B (Equiv.swap i j)) (permutedBlocks (Equiv.swap i j) π) 0
        →ₗ[ℂ] ℂ) :
      ∃ a : RegularFunction T Unit, ∀ χ : (Set.univ : Set (ParameterCharacter T Unit)),
        d.val χ.val * a.val χ.val = ℓ (P.fixedSliceNumerator χ.val v) := by
    obtain ⟨a, ha⟩ := (isPolynomialOn_scalar_iff _).mp ((hA v).linearMap ℓ)
    obtain ⟨m, q, hq⟩ := exists_slicePolynomial T a
    have ha₀ : a.val χ₀ = 0 := (ha ⟨χ₀, trivial⟩).symm.trans (by
      change ℓ (P.fixedSliceNumerator χ₀ v) = 0
      rw [hA₀, map_zero])
    obtain ⟨-, hquot, -⟩ := exists_sliceRootQuotient T a m q hq χ₀ ha₀
    refine ⟨shiftedSlicePolynomial T m (q /ₘ (Polynomial.X - Polynomial.C c)), fun χ => ?_⟩
    have h₁ := ha χ
    rw [hquot] at h₁
    exact h₁.symm
  obtain ⟨A, hApoly, hdivide⟩ := exists_polynomial_operator_quotient_of_linear_tests d hd
    (fun χ => P.fixedSliceNumerator χ.val) hA htest
  obtain ⟨Q, hQden, hQnum⟩ := P.exists_quotientAdjacentSlice d b₀ hden
    (fun χ => A ⟨χ, trivial⟩) hApoly (fun χ => hdivide ⟨χ, trivial⟩)
  have hQ := P.isAdjacentSliceNormalization_of_cancel Q P₀ hij h₀ hP d
    (hden.trans (by rw [hQden])) hQnum
  exact ih _ hdeg Q hQ n r₀ (by rw [hQden]; exact hr₀) rfl

end RationalFamily

end Langlands.NormalizedIntertwining
