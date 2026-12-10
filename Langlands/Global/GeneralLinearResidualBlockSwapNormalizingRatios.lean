import Langlands.Global.GeneralLinearResidualBlockSwapNormalizedFactorization
import Langlands.Global.GeneralLinearResidualBlockSwapLocalScalars
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizePresentation

/-! # Local normalizing ratios of the block swap

In the global normalization of the block-swap constant term (Mœglin–Waldspurger, *Le spectre
résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), §I.1 and the proof of Lemma III.1), the product of
the local normalizing ratios over the places of a finite set is the quotient of partial
`L`-functions times `ε`-factors that is omitted in the partial normalization. This module
identifies the product of the local ratios of normalizing numerator to normalizing denominator
used in `blockSwapArchimedeanIntegral_normalized` with the local scalar product
`blockSwapLocalScalarProduct` and with the omitted scalar `blockSwapOmittedScalar`, and shows
that the normalizing denominators do not vanish on a right half-plane.

* `archimedeanBlockSwapNormalizingNumerator_eq`, `finiteBlockSwapNormalizingNumerator_eq` and
  the analogues for the denominators: the normalizing scalars at `s` are the two-block ones at
  `![s, 0]`.
* `exists_archimedeanBlockSwapNormalizingDenominator_ne_zero`,
  `exists_finiteBlockSwapNormalizingDenominator_ne_zero`: nonvanishing on a right half-plane.
* `blockSwapNormalizingRatios_eq_omittedScalar`: the product of the local ratios, for the
  standard parameter systems `standardPlaceSystem`, is the omitted scalar at `s`.
-/

noncomputable section

universe u

open scoped Classical

set_option autoImplicit false

namespace Langlands.Global.CuspidalPairEisenstein

open NumberField Langlands.Automorphic InfinitePlaceFamily Langlands.Archimedean
open Langlands.NormalizedIntertwining.Archimedean (ParameterSystem realParameterSystem
  complexParameterSystem)
open LocalFactor.Archimedean
open ArchimedeanSection (placeParameter)
open CompletionPadic (padicField)
open Langlands.Global.GeneralLinearResidual (blockSwapLocalScalarProduct blockSwapOmittedScalar
  blockSwapOmittedScalar_eq_localScalarProduct)
open Langlands.Global.CuspidalPairFunctionalEquation (FinitePairFactorChoice
  HasIrreducibleAdmissibleComponents)
open Langlands.Global.CuspidalPairPoles (omittedPairDenominator completedPairEpsilonProduct
  FinitePairLChoice)

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ}

/-! ### The two-block normalizing scalars -/

section TwoBlock

variable {K : Type} [RCLike K] [MeasurableSpace K]

/-- The archimedean normalizing numerator of the interchange of two blocks at `x` is the
denominator of the pair `L`-factor at `1 + (x 0 - x 1)`. -/
theorem archimedeanNormalizingNumerator_swap (S : ParameterSystem K)
    (ds : Fin 2 → List S.Param) (x : Fin 2 → ℂ) :
    Langlands.NormalizedIntertwining.Archimedean.normalizingNumerator S
        (Equiv.swap (0 : Fin 2) 1) ds x =
      (S.pairL (ds 0) ((ds 1).map S.dual)).denominator (1 + (x 0 - x 1)) := by
  rw [Langlands.NormalizedIntertwining.Archimedean.normalizingNumerator,
    permutationInversions_blockSwap, Finset.prod_singleton, add_sub_assoc]

/-- The archimedean normalizing denominator of the interchange of two blocks at `x` is the
denominator of the pair `L`-factor at `x 0 - x 1` times the pair `ε`-factor there. -/
theorem archimedeanNormalizingDenominator_swap (S : ParameterSystem K)
    (ds : Fin 2 → List S.Param) (a : Kˣ) (x : Fin 2 → ℂ) :
    Langlands.NormalizedIntertwining.Archimedean.normalizingDenominator S
        (Equiv.swap (0 : Fin 2) 1) ds a x =
      (S.pairL (ds 0) ((ds 1).map S.dual)).denominator (x 0 - x 1) *
        (S.pairEpsilon (ds 0) ((ds 1).map S.dual) a (x 0 - x 1) : ℂ) := by
  rw [Langlands.NormalizedIntertwining.Archimedean.normalizingDenominator,
    permutationInversions_blockSwap, Finset.prod_singleton]

end TwoBlock

/-- The finite normalizing numerator of the interchange of two blocks at `x` is the pair
`L`-polynomial evaluated at `q^{-(1 + (x 0 - x 1))}`. -/
theorem finiteNormalizingNumerator_swap {p : ℕ} [Fact p.Prime] {K : PadicField p}
    (T : K.TopologicalData)
    (L : Fin 2 → Fin 2 → Polynomial ℂ) (x : Fin 2 → ℂ) :
    Langlands.NormalizedIntertwining.normalizingNumerator T (Equiv.swap (0 : Fin 2) 1) L x =
      (L 0 1).eval (RankinSelberg.spectralPoint T.residueCardinality (1 + (x 0 - x 1))) := by
  rw [Langlands.NormalizedIntertwining.normalizingNumerator, permutationInversions_blockSwap,
    Finset.prod_singleton, add_sub_assoc]

/-- The finite normalizing denominator of the interchange of two blocks at `x` is the pair
`L`-polynomial evaluated at `q^{-(x 0 - x 1)}` times the `ε`-monomial there. -/
theorem finiteNormalizingDenominator_swap {p : ℕ} [Fact p.Prime] {K : PadicField p}
    (T : K.TopologicalData)
    (L : Fin 2 → Fin 2 → Polynomial ℂ) (ε : Fin 2 → Fin 2 → ℂˣ × ℤ) (x : Fin 2 → ℂ) :
    Langlands.NormalizedIntertwining.normalizingDenominator T (Equiv.swap (0 : Fin 2) 1) L ε x =
      (L 0 1).eval (RankinSelberg.spectralPoint T.residueCardinality (x 0 - x 1)) *
        RankinSelberg.epsilonMonomial T.residueCardinality (ε 0 1).1 (ε 0 1).2 (x 0 - x 1) := by
  rw [Langlands.NormalizedIntertwining.normalizingDenominator, permutationInversions_blockSwap,
    Finset.prod_singleton]

/-- The difference of the coordinates of `![s, 0]` is `s`. -/
theorem vecCons_zero_sub (s : ℂ) : (![s, 0] : Fin 2 → ℂ) 0 - (![s, 0] : Fin 2 → ℂ) 1 = s := by
  simp

/-- The difference of the coordinates of the balanced parameter of `s` is `s`. -/
theorem balancedTwoBlockParameter_sub' (s : ℂ) :
    Langlands.NormalizedIntertwining.balancedTwoBlockParameter s 0 -
      Langlands.NormalizedIntertwining.balancedTwoBlockParameter s 1 = s := by
  simp only [Langlands.NormalizedIntertwining.balancedTwoBlockParameter]
  simp

/-! ### The standard parameter systems at the infinite places -/

/-- The standard parameter system at an indexed infinite place: the real system at real places
and the complex system at complex places. -/
def standardPlaceSystem : (i : Index F) → ParameterSystem (placeField i)
  | .inl _ => realParameterSystem
  | .inr _ => complexParameterSystem

/-- Two-block parameters at the indexed infinite places, assembled from real and complex ones. -/
def standardPlaceParams (dR : {v : InfinitePlace F // v.IsReal} → Fin 2 → List RealBlock)
    (dC : {v : InfinitePlace F // v.IsComplex} → Fin 2 → List ComplexCharacterData) :
    (i : Index F) → Fin 2 → List (standardPlaceSystem i).Param
  | .inl v => dR v
  | .inr v => dC v

/-- Units at the indexed infinite places, assembled from real and complex ones. -/
def standardPlaceUnits (aR : {v : InfinitePlace F // v.IsReal} → ℝˣ)
    (aC : {v : InfinitePlace F // v.IsComplex} → ℂˣ) : (i : Index F) → (placeField i)ˣ
  | .inl v => aR v
  | .inr v => aC v

/-- The pair `ε`-factors of the standard parameter systems are entire. -/
theorem differentiable_standardPlaceSystem_pairEpsilon :
    ∀ (i : Index F) (a : (placeField i)ˣ) (xs ys : List (standardPlaceSystem i).Param),
      Differentiable ℂ (fun z => ((standardPlaceSystem i).pairEpsilon xs ys a z : ℂ))
  | .inl _ => fun a xs ys =>
      Langlands.NormalizedIntertwining.Archimedean.realPairEpsilon_differentiable a xs ys
  | .inr _ => fun a xs ys =>
      Langlands.NormalizedIntertwining.Archimedean.complexPairEpsilon_differentiable a xs ys

/-- The pair `L`-factors of the standard parameter systems are regular on the right half-plane
cut out by the exponents. -/
theorem standardPlaceSystem_pairL_denominator_ne_zero :
    ∀ (i : Index F) (xs ys : List (standardPlaceSystem i).Param) (z : ℂ),
      (∀ x ∈ xs, ∀ y ∈ ys,
        0 < z.re + (standardPlaceSystem i).exponentRe x + (standardPlaceSystem i).exponentRe y) →
        ((standardPlaceSystem i).pairL xs ys).denominator z ≠ 0
  | .inl _ => fun xs ys z h => realPairLFactorRightHalfPlaneRegularity xs ys z h
  | .inr _ => fun xs ys z h => complexPairLFactorRightHalfPlaneRegularity xs ys z h

/-! ### The normalizing scalars as functions of `s` -/

/-- The archimedean normalizing numerator of the block swap at `s` is the two-block normalizing
numerator at `![s, 0]`: it depends only on the difference `s` of the two coordinates of
`placeParameter r t s`. -/
theorem archimedeanBlockSwapNormalizingNumerator_eq
    (Sys : ∀ i : Index F, ParameterSystem (placeField i))
    (ds : ∀ i, Fin (blockShape r t).length → List (Sys i).Param) (i : Index F) (s : ℂ) :
    archimedeanBlockSwapNormalizingNumerator Sys ds i s =
      Langlands.NormalizedIntertwining.Archimedean.normalizingNumerator (Sys i)
        (Equiv.swap (0 : Fin 2) 1) (ds i) ![s, 0] := by
  have h1 := archimedeanNormalizingNumerator_swap (Sys i) (ds i) (placeParameter r t s)
  have h2 := archimedeanNormalizingNumerator_swap (Sys i) (ds i) ![s, 0]
  rw [placeParameter_sub] at h1
  rw [vecCons_zero_sub] at h2
  exact h1.trans h2.symm

/-- The archimedean normalizing denominator of the block swap at `s` is the two-block
normalizing denominator at `![s, 0]`. -/
theorem archimedeanBlockSwapNormalizingDenominator_eq
    (Sys : ∀ i : Index F, ParameterSystem (placeField i))
    (ds : ∀ i, Fin (blockShape r t).length → List (Sys i).Param)
    (a : ∀ i : Index F, (placeField i)ˣ) (i : Index F) (s : ℂ) :
    archimedeanBlockSwapNormalizingDenominator Sys ds a i s =
      Langlands.NormalizedIntertwining.Archimedean.normalizingDenominator (Sys i)
        (Equiv.swap (0 : Fin 2) 1) (ds i) (a i) ![s, 0] := by
  have h1 := archimedeanNormalizingDenominator_swap (Sys i) (ds i) (a i) (placeParameter r t s)
  have h2 := archimedeanNormalizingDenominator_swap (Sys i) (ds i) (a i) ![s, 0]
  rw [placeParameter_sub] at h1
  rw [vecCons_zero_sub] at h2
  exact h1.trans h2.symm

/-- The archimedean normalizing denominators of the block swap do not vanish on a common right
half-plane, when the pair `L`-factors are regular on the right half-planes cut out by the
exponents. -/
theorem exists_archimedeanBlockSwapNormalizingDenominator_ne_zero
    (Sys : ∀ i : Index F, ParameterSystem (placeField i))
    (ds : ∀ i, Fin (blockShape r t).length → List (Sys i).Param)
    (a : ∀ i : Index F, (placeField i)ˣ)
    (hL : ∀ i xs ys (z : ℂ),
      (∀ x ∈ xs, ∀ y ∈ ys, 0 < z.re + (Sys i).exponentRe x + (Sys i).exponentRe y) →
        ((Sys i).pairL xs ys).denominator z ≠ 0) :
    ∃ c : ℝ, ∀ s : ℂ, c < s.re → ∀ i,
      archimedeanBlockSwapNormalizingDenominator Sys ds a i s ≠ 0 := by
  let b : Index F → ℝ := fun i =>
    ((ds i (0 : Fin 2)).map fun x => |(Sys i).exponentRe x|).sum +
      (((ds i (1 : Fin 2)).map (Sys i).dual).map fun y => |(Sys i).exponentRe y|).sum
  refine ⟨∑ i, |b i|, fun s hs i => ?_⟩
  have hb : b i < s.re := BlockSwapCleared.lt_of_sum_abs_lt b i hs
  have h1 := archimedeanNormalizingDenominator_swap (Sys i) (ds i) (a i) (placeParameter r t s)
  rw [placeParameter_sub] at h1
  have h2 : archimedeanBlockSwapNormalizingDenominator Sys ds a i s = _ := h1
  rw [h2]
  refine mul_ne_zero (hL i _ _ s fun x hx y hy => ?_) (Units.ne_zero _)
  have hx' : |(Sys i).exponentRe x| ≤
      ((ds i (0 : Fin 2)).map fun x => |(Sys i).exponentRe x|).sum :=
    List.single_le_sum (fun _ h => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      exact abs_nonneg _) _ (List.mem_map_of_mem hx)
  have hy' : |(Sys i).exponentRe y| ≤
      (((ds i (1 : Fin 2)).map (Sys i).dual).map fun y => |(Sys i).exponentRe y|).sum :=
    List.single_le_sum (fun _ h => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
      exact abs_nonneg _) _ (List.mem_map_of_mem hy)
  have hx'' := neg_abs_le ((Sys i).exponentRe x)
  have hy'' := neg_abs_le ((Sys i).exponentRe y)
  simp only [b] at hb
  linarith

section Finite

variable [CompactSpace (AdeleQuotient F)]
  {T Td : CuspidalOperatorRealization F r} {T' Td' : CuspidalOperatorRealization F t}
  {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)}
  {P : CuspidalSpectralPresentation.{u, u} T} {P' : CuspidalSpectralPresentation.{u, u} T'}
  {Pd : CuspidalSpectralPresentation.{u, u} Td} {Pd' : CuspidalSpectralPresentation.{u, u} Td'}
  {h : HasIrreducibleAdmissibleComponents P} {h' : HasIrreducibleAdmissibleComponents P'}
  {hd : HasIrreducibleAdmissibleComponents Pd} {hd' : HasIrreducibleAdmissibleComponents Pd'}

/-- The finite normalizing numerator of the block swap at `s` is the two-block normalizing
numerator at `![s, 0]`. -/
theorem finiteBlockSwapNormalizingNumerator_eq
    (e : FinitePairFactorChoice ψ P P' Pd Pd' h h' hd hd') (v : FinitePlace F) (s : ℂ) :
    finiteBlockSwapNormalizingNumerator e v s =
      Langlands.NormalizedIntertwining.normalizingNumerator (padicField v).canonicalTopologicalData
        (Equiv.swap (0 : Fin 2) 1) (fun _ _ => e.lPolynomial v) ![s, 0] := by
  have h1 := finiteNormalizingNumerator_swap (padicField v).canonicalTopologicalData
    (fun _ _ => e.lPolynomial v) (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s)
  have h2 := finiteNormalizingNumerator_swap (padicField v).canonicalTopologicalData
    (fun _ _ => e.lPolynomial v) ![s, 0]
  rw [balancedTwoBlockParameter_sub'] at h1
  rw [vecCons_zero_sub] at h2
  exact h1.trans h2.symm

/-- The finite normalizing denominator of the block swap at `s` is the two-block normalizing
denominator at `![s, 0]`. -/
theorem finiteBlockSwapNormalizingDenominator_eq
    (e : FinitePairFactorChoice ψ P P' Pd Pd' h h' hd hd') (v : FinitePlace F) (s : ℂ) :
    finiteBlockSwapNormalizingDenominator e v s =
      Langlands.NormalizedIntertwining.normalizingDenominator
        (padicField v).canonicalTopologicalData (Equiv.swap (0 : Fin 2) 1)
        (fun _ _ => e.lPolynomial v) (fun _ _ => e.epsilon v) ![s, 0] := by
  have h1 := finiteNormalizingDenominator_swap (padicField v).canonicalTopologicalData
    (fun _ _ => e.lPolynomial v) (fun _ _ => e.epsilon v)
    (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s)
  have h2 := finiteNormalizingDenominator_swap (padicField v).canonicalTopologicalData
    (fun _ _ => e.lPolynomial v) (fun _ _ => e.epsilon v) ![s, 0]
  rw [balancedTwoBlockParameter_sub'] at h1
  rw [vecCons_zero_sub] at h2
  exact h1.trans h2.symm

/-- The finite normalizing denominators of the block swap at the places of a finite set `S` do
not vanish on a common right half-plane. -/
theorem exists_finiteBlockSwapNormalizingDenominator_ne_zero
    (e : FinitePairFactorChoice ψ P P' Pd Pd' h h' hd hd') (S : Finset (FinitePlace F)) :
    ∃ c : ℝ, ∀ s : ℂ, c < s.re → ∀ v : S, finiteBlockSwapNormalizingDenominator e v.1 s ≠ 0 := by
  have hex : ∀ v : S, ∃ M : ℝ, ∀ s : ℂ, M < s.re →
      finiteBlockSwapNormalizingDenominator e v.1 s ≠ 0 := by
    intro v
    have hP : (e.lPolynomial v.1).coeff 0 = 1 := by
      obtain ⟨_, _, _, _, _, _, _, _, hL⟩ := e.lPolynomial_spec v.1
      exact hL.coeff_zero
    have hne : e.lPolynomial v.1 ≠ 0 := fun h0 => by simp [h0] at hP
    have hq := (padicField v.1).canonicalTopologicalData.residueCardinality_gt_one
    obtain ⟨M, hM⟩ := exists_eval_spectralPoint_one_add_ne_zero hne hq
    refine ⟨M + 1, fun s hs => ?_⟩
    have h1 := finiteNormalizingDenominator_swap (padicField v.1).canonicalTopologicalData
      (fun _ _ => e.lPolynomial v.1) (fun _ _ => e.epsilon v.1)
      (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s)
    rw [balancedTwoBlockParameter_sub'] at h1
    have h2 : finiteBlockSwapNormalizingDenominator e v.1 s = _ := h1
    rw [h2]
    refine mul_ne_zero ?_ (RankinSelberg.epsilonMonomial_ne_zero _
      (by exact_mod_cast (by omega : 0 < (padicField v.1).canonicalTopologicalData.residueCardinality))
      _ _ _)
    have h3 := hM (s - 1) (by simp only [Complex.sub_re, Complex.one_re]; linarith)
    have h4 : 1 + (s - 1) = s := by ring
    rw [h4] at h3
    exact h3
  choose M hM using hex
  exact ⟨∑ v, |M v|, fun s hs v => hM v s (BlockSwapCleared.lt_of_sum_abs_lt M v hs)⟩

/-- **The local normalizing ratios of the block swap.** For the standard parameter systems with
real and complex parameters `dR`, `dC` and units `aR`, `aC`, the product of the archimedean
ratios of normalizing numerator to normalizing denominator at `s`, times the product of the
finite ratios over `S` for the factor choice `e`, is the local scalar product at `![s, 0]`. -/
theorem blockSwapNormalizingRatios_eq_localScalarProduct
    (e : FinitePairFactorChoice ψ P P' Pd Pd' h h' hd hd') (S : Finset (FinitePlace F))
    (dR : {v : InfinitePlace F // v.IsReal} → Fin 2 → List RealBlock)
    (dC : {v : InfinitePlace F // v.IsComplex} → Fin 2 → List ComplexCharacterData)
    (aR : {v : InfinitePlace F // v.IsReal} → ℝˣ)
    (aC : {v : InfinitePlace F // v.IsComplex} → ℂˣ) (s : ℂ) :
    (∏ i, archimedeanBlockSwapNormalizingNumerator (r := r) (t := t) standardPlaceSystem
          (standardPlaceParams dR dC) i s /
        archimedeanBlockSwapNormalizingDenominator (r := r) (t := t) standardPlaceSystem
          (standardPlaceParams dR dC) (standardPlaceUnits aR aC) i s) *
      ∏ v : S, finiteBlockSwapNormalizingNumerator e v.1 s /
        finiteBlockSwapNormalizingDenominator e v.1 s =
    blockSwapLocalScalarProduct S dR dC aR aC (fun v _ _ => e.lPolynomial v)
      (fun v _ _ => e.epsilon v) ![s, 0] := by
  unfold blockSwapLocalScalarProduct
  rw [Fintype.prod_sum_type, ← Finset.prod_coe_sort S]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_
  · refine Finset.prod_congr rfl fun v _ => ?_
    exact congrArg₂ (· / ·)
      (archimedeanBlockSwapNormalizingNumerator_eq (r := r) (t := t) standardPlaceSystem
        (standardPlaceParams dR dC) (.inl v) s)
      (archimedeanBlockSwapNormalizingDenominator_eq (r := r) (t := t) standardPlaceSystem
        (standardPlaceParams dR dC) (standardPlaceUnits aR aC) (.inl v) s)
  · refine Finset.prod_congr rfl fun v _ => ?_
    exact congrArg₂ (· / ·)
      (archimedeanBlockSwapNormalizingNumerator_eq (r := r) (t := t) standardPlaceSystem
        (standardPlaceParams dR dC) (.inr v) s)
      (archimedeanBlockSwapNormalizingDenominator_eq (r := r) (t := t) standardPlaceSystem
        (standardPlaceParams dR dC) (standardPlaceUnits aR aC) (.inr v) s)
  · refine Finset.prod_congr rfl fun v _ => ?_
    exact congrArg₂ (· / ·) (finiteBlockSwapNormalizingNumerator_eq e v.1 s)
      (finiteBlockSwapNormalizingDenominator_eq e v.1 s)

/-- **The local normalizing ratios give the omitted scalar.** With the standard parameter
systems, the product of the archimedean normalizing ratios of the block swap at `s` times the
product of the finite ones over `S` is the omitted scalar at `s` of the pair data used in the
completion: the first block's parameters against the duals of the second block's. -/
theorem blockSwapNormalizingRatios_eq_omittedScalar
    (e : FinitePairFactorChoice ψ P P' Pd Pd' h h' hd hd') (S : Finset (FinitePlace F))
    (dR : {v : InfinitePlace F // v.IsReal} → Fin 2 → List RealBlock)
    (dC : {v : InfinitePlace F // v.IsComplex} → Fin 2 → List ComplexCharacterData)
    (aR : {v : InfinitePlace F // v.IsReal} → ℝˣ)
    (aC : {v : InfinitePlace F // v.IsComplex} → ℂˣ) (s : ℂ) :
    (∏ i, archimedeanBlockSwapNormalizingNumerator (r := r) (t := t) standardPlaceSystem
          (standardPlaceParams dR dC) i s /
        archimedeanBlockSwapNormalizingDenominator (r := r) (t := t) standardPlaceSystem
          (standardPlaceParams dR dC) (standardPlaceUnits aR aC) i s) *
      ∏ v : S, finiteBlockSwapNormalizingNumerator e v.1 s /
        finiteBlockSwapNormalizingDenominator e v.1 s =
    blockSwapOmittedScalar (omittedPairDenominator (FinitePairLChoice.ofFactorChoice e) S
        (fun v => dR v 0) (fun v => (dR v 1).map realParameterSystem.dual)
        (fun v => dC v 0) (fun v => (dC v 1).map complexParameterSystem.dual))
      (completedPairEpsilonProduct e S
        (fun v => dR v 0) (fun v => (dR v 1).map realParameterSystem.dual)
        (fun v => dC v 0) (fun v => (dC v 1).map complexParameterSystem.dual) aR aC) s := by
  rw [blockSwapNormalizingRatios_eq_localScalarProduct,
    ← blockSwapOmittedScalar_eq_localScalarProduct e S dR dC aR aC _ _ (fun _ _ => rfl)
      (fun _ _ => rfl), vecCons_zero_sub]

end Finite

end Langlands.Global.CuspidalPairEisenstein
