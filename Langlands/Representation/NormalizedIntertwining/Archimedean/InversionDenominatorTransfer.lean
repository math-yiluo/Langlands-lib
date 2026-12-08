import Langlands.Representation.NormalizedIntertwining.Archimedean.InversionDenominator
import Langlands.Representation.NormalizedIntertwining.Archimedean.AdjacentSimplePresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonStrictCone
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexSingletonRefinementScalars
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizedPresentationExistence
import Langlands.Representation.NormalizedIntertwining.Archimedean.PresentationTransfer
import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedDistributionQuotientProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.GLOneCharacterBlock
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviDerivative
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviMajorantIntegrability
import Langlands.Representation.NormalizedIntertwining.Archimedean.IntertwiningMajorantIntegrabilityProof

/-! # Transfer and normalization of inversion product denominators -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean BlockShape
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open Langlands.Analysis.SeveralComplex
open MeasureTheory

set_option backward.isDefEq.respectTransparency false

/-- Pulling back an inversion product along singleton refinement groups the factors belonging
to the coordinate pairs of each inverted block pair. -/
theorem IsInversionProduct.comp_singletonParameter {N : ℕ} (B : BlockShape N)
    (σ : Equiv.Perm (Fin B.length)) {D : (Fin N → ℂ) → ℂ}
    (hD : IsInversionProduct (singletonPermutation B σ) D)
    (hne : ∃ s, D (singletonParameter B s) ≠ 0) :
    IsInversionProduct σ (fun s => D (singletonParameter B s)) := by
  obtain ⟨d, hd, hprod⟩ := hD
  let e (ij : Fin B.length × Fin B.length) (z : ℂ) : ℂ :=
    ∏ a : Fin (B.size ij.1), ∏ b : Fin (B.size ij.2), d (B.index ij.1 a, B.index ij.2 b) z
  have he (s : Fin B.length → ℂ) :
      D (singletonParameter B s) =
        ∏ ij ∈ permutationInversions B.length σ, e ij (s ij.1 - s ij.2) := by
    rw [hprod, prod_singletonPermutation_inversions B σ]
    simp only [singletonParameter, LeviTensor.coordinateBlock_index, e]
  obtain ⟨s₀, hs₀⟩ := hne
  rw [he] at hs₀
  refine ⟨e, fun ij hij => ⟨?_, ?_⟩, he⟩
  · refine Differentiable.fun_finsetProd fun a _ => Differentiable.fun_finsetProd fun b _ => (hd _ ?_).1
    apply (mem_singletonPermutation_inversions_iff B σ _ _).mpr
    simpa only [LeviTensor.coordinateBlock_index] using hij
  · exact fun hz => (Finset.prod_ne_zero_iff.mp hs₀ ij hij) (congrFun hz (s₀ ij.1 - s₀ ij.2))

section Normalization

variable {F : Type} [RCLike F] [MeasurableSpace F] {N : ℕ}
  {B : BlockShape N} {π : Blocks F B} {S : ParameterSystem F} {a : Fˣ}
  {σ : Equiv.Perm (Fin B.length)} {ds : Fin B.length → List S.Param}

/-- Normalization preserves an inversion product denominator when the normalizing numerator
is nonzero at some point and the epsilon factors are entire. -/
theorem exists_normalizedPresentation_with_denominator
    {P₀ : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hds : IsBlockParameters S π ds)
    (hP₀ : IsUnnormalizedPresentation (S.selfDualMeasure a) σ π P₀)
    (hprod : IsInversionProduct σ P₀.den)
    (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (hnum : ∃ t, normalizingNumerator S σ ds t ≠ 0) :
    ∃ P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ),
      IsNormalizedPresentation S a σ π P ∧ IsInversionProduct σ P.den := by
  have hden : P₀.den ≠ 0 := by
    obtain ⟨s, hs⟩ := P₀.den_ne_zero
    exact fun h => hs (congrFun h s)
  have hopen : IsOpen {t | normalizingNumerator S σ ds t ≠ 0} :=
    isOpen_ne_fun (normalizingNumerator_differentiable σ ds).continuous continuous_const
  obtain ⟨t, ht, ht'⟩ := (dense_ne_zero P₀.den_differentiable hden).exists_mem_open hopen hnum
  have h : ∃ t, normalizingNumerator S σ ds t ≠ 0 ∧ P₀.IsRegularAt t := ⟨t, ht', ht⟩
  let P := normalizePresentation P₀ hε h
  obtain ⟨d, hd, hPden⟩ := hprod
  let L (ij : Fin B.length × Fin B.length) (z : ℂ) : ℂ :=
    (S.pairL (ds ij.1) ((ds ij.2).map S.dual)).denominator (1 + z)
  let e (ij : Fin B.length × Fin B.length) (z : ℂ) : ℂ := L ij z * d ij z
  have he (s : Fin B.length → ℂ) :
      P.den s = ∏ ij ∈ permutationInversions B.length σ, e ij (s ij.1 - s ij.2) := by
    change normalizingNumerator S σ ds s * P₀.den s = _
    rw [normalizingNumerator, hPden, ← Finset.prod_mul_distrib]
    simp only [e, L, add_sub_assoc]
  have hne : P.den t ≠ 0 := mul_ne_zero ht' ht
  rw [he] at hne
  refine ⟨P, normalizePresentation_isNormalized hds hP₀ hε h, e, fun ij hij => ⟨?_, ?_⟩, he⟩
  · exact ((S.pairL (ds ij.1) ((ds ij.2).map S.dual)).entire.comp
      ((differentiable_const (1 : ℂ)).add differentiable_id)).mul (hd ij hij).1
  · exact fun hz => (Finset.prod_ne_zero_iff.mp hne ij hij) (congrFun hz (t ij.1 - t ij.2))

end Normalization

section Quotients

variable {F : Type} [RCLike F]

local instance compactMeasurableSpace (n : ℕ) : MeasurableSpace (unitaryCompact F n) := borel _
local instance compactBorelSpace (n : ℕ) : BorelSpace (unitaryCompact F n) := ⟨rfl⟩

private theorem isLeviQuotient_of_distributionQuotient (hind : InducedDistributionQuotientFor F)
    {N : ℕ} (B : BlockShape N) (π : Blocks F B)
    (χ : Fin B.length → ℕ → Fˣ → ℂ) {r : Fin B.length → ℕ}
    (D : ∀ i, Fin (r i) → List (Matrix (Fin (B.size i)) (Fin (B.size i)) F))
    (c : ∀ i, Fin (r i) → ℂ) (ν : ∀ i, Fin (r i) → Measure (unitaryCompact F (B.size i)))
    (πt : Blocks F (singletons N))
    (hχ : ∀ i a, Continuous (χ i a) ∧ χ i a 1 = 1 ∧ ∀ x y, χ i a (x * y) = χ i a x * χ i a y)
    (hν : ∀ i j, IsFiniteMeasure (ν i j))
    (hD : ∀ i j, ∀ X ∈ D i j, X.conjTranspose = -X)
    (hT : ∀ i, ∀ f ∈ kFiniteFunctions (principalSeries F (B.size i) (χ i))
        (unitaryCompact F (B.size i)),
      distributionTransform F (D i) (c i) (ν i) f ∈ (π i).KFinite)
    (hsurj : ∀ i, ∀ f ∈ (π i).KFinite, ∃ f' ∈ kFiniteFunctions (principalSeries F (B.size i) (χ i))
        (unitaryCompact F (B.size i)),
      distributionTransform F (D i) (c i) (ν i) f' = f)
    (hspan : ∀ p : Fin N, (πt p).space = Submodule.span ℂ
      {fun g : Langlands.GeneralLinear 1 F =>
        χ (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2 (Matrix.GeneralLinearGroup.det g)}) :
    IsLeviQuotient B π πt D c ν := by
  have hl := hind N B π χ r D c ν πt hχ hν hD hT hsurj hspan
  exact ⟨hν, hD, fun s f hf => ((hl s).1 f hf).1, fun s f hf => ((hl s).1 f hf).2,
    fun s => (hl s).2⟩

variable [MeasurableSpace F] [BorelSpace F]

private theorem exists_unnormalizedPresentation_with_denominator_of_distributionQuotient
    (hprincipal : PrincipalSeriesDistributionQuotientFor F)
    (hind : InducedDistributionQuotientFor F)
    (hsmooth : ∀ η : Fˣ → ℂ, Continuous η → η 1 = 1 →
      (∀ a b, η (a * b) = η a * η b) → GLOneBlock.IsSmoothCharacter η)
    (hsingle : ∀ (μ : AdditiveHaarMeasure F) (N : ℕ) (πt : Blocks F (singletons N)),
      (∀ l, (πt l).IsIrreducibleAdmissible) → ∀ τ : Equiv.Perm (Fin N),
        ∃ P, IsUnnormalizedPresentation μ τ πt P ∧ IsInversionProduct τ P.den)
    (μ : AdditiveHaarMeasure F) {N : ℕ} (B : BlockShape N) (π : Blocks F B)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible) (σ : Equiv.Perm (Fin B.length)) :
    ∃ P, IsUnnormalizedPresentation μ σ π P ∧ IsInversionProduct σ P.den := by
  choose χ hχ r D c ν hν hD hT hsurj using fun i => hprincipal (B.size i) (π i) (hπ i)
  let η (l : Fin N) : Fˣ → ℂ := χ (B.indexEquiv.symm l).1 (B.indexEquiv.symm l).2
  have hη (l : Fin N) : GLOneBlock.IsSmoothCharacter (η l) :=
    hsmooth _ (hχ _ _).1 (hχ _ _).2.1 (hχ _ _).2.2
  let πt : Blocks F (singletons N) := fun l => GLOneBlock.characterBlock (hη l)
  let τ := singletonPermutation B σ
  have hQ : IsLeviQuotient B π πt D c ν :=
    isLeviQuotient_of_distributionQuotient hind B π χ D c ν πt hχ hν hD hT hsurj fun _ => rfl
  have hQ' : IsLeviQuotient (permutedShape B σ) (permutedBlocks σ π)
        (permutedBlocks τ πt : Blocks F (singletons N))
        (r := fun i => r (σ⁻¹ i)) (fun i => D (σ⁻¹ i)) (fun i => c (σ⁻¹ i))
        (fun i => ν (σ⁻¹ i)) := by
    refine isLeviQuotient_of_distributionQuotient hind
      (permutedShape B σ) (permutedBlocks σ π) (fun i => χ (σ⁻¹ i))
      (r := fun i => r (σ⁻¹ i)) (fun i => D (σ⁻¹ i)) (fun i => c (σ⁻¹ i))
      (fun i => ν (σ⁻¹ i)) (permutedBlocks τ πt : Blocks F (singletons N))
      (fun i => hχ (σ⁻¹ i)) (fun i => hν (σ⁻¹ i)) (fun i => hD (σ⁻¹ i))
      (fun i => hT (σ⁻¹ i)) (fun i => hsurj (σ⁻¹ i)) ?_
    intro l
    change Submodule.span ℂ {(fun g : Langlands.GeneralLinear 1 F =>
      χ (B.coordinateBlock ((B.blockPermutation σ⁻¹)⁻¹ l))
        ((B.indexEquiv.symm ((B.blockPermutation σ⁻¹)⁻¹ l)).2 : ℕ)
        (Matrix.GeneralLinearGroup.det g))} = _
    rw [coordinateBlock_blockPermutation_inv, position_blockPermutation_inv]
    rfl
  let χt (l : Fin N) : Langlands.GeneralLinear 1 F →* ℂˣ :=
    detCharacterHom 1 (η l) (hη l).map_one (hη l).map_mul
  have hχt (l : Fin N) (v : (πt l).KFinite) (g : Langlands.GeneralLinear 1 F) :
      v.val g = (χt l g : ℂ) * v.val 1 :=
    GLOneBlock.characterBlock_apply (hη l) v g
  have hχtmem (l : Fin N) : (fun g => (χt l g : ℂ)) ∈ (πt l).space :=
    (GLOneBlock.detChar_mem_kFinite (hη l)).1
  have hχspan (l : Fin N) (f : Langlands.GeneralLinear 1 F → ℂ) (hf : f ∈ (πt l).KFinite) :
      ∃ b : ℂ, f = b • (fun g => (χt l g : ℂ)) := by
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hf.1
    exact ⟨b, hb.symm⟩
  choose C α hC using fun l => (hη l).growth
  have hgrowth (a : Fin N → Fˣ) (l : Fin N) :
      ‖(χt l (singletonLevi F a l) : ℂ)‖ ≤ (∑ j, |C j|) * ‖(a l : F)‖ ^ α l := by
    have hdet : Matrix.GeneralLinearGroup.det (singletonLevi F a l) = a l :=
      Units.ext (by simp [GeneralLinear.scalar])
    change ‖η l (Matrix.GeneralLinearGroup.det (singletonLevi F a l))‖ ≤ _
    rw [hdet]
    have hle : C l ≤ ∑ j, |C j| := (le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (C j)) (Finset.mem_univ l))
    exact (hC l (a l)).trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (norm_nonneg _) _))
  have hmaj := exists_integrable_leviSupMajorant
    MajorantIntegrability.intertwiningMajorantIntegrabilityFor μ B σ
    (π := πt) (fun l g => (χt l g : ℂ)) (fun l => by rw [map_one]; rfl) hχspan hgrowth
  obtain ⟨P, hP, hprod⟩ := hsingle μ N πt
    (fun l => GLOneBlock.isIrreducibleAdmissible_characterBlock (hη l)) τ
  obtain ⟨Q, hQu, hQden⟩ := exists_unnormalizedPresentation_of_leviQuotient μ B σ hQ hQ'
    χt hχt hχtmem (fun l => χt (τ⁻¹ l)) (fun l => hχt (τ⁻¹ l)) (fun l => hχtmem (τ⁻¹ l))
    P hP hmaj
  refine ⟨Q, hQu, ?_⟩
  have hne : ∃ s, P.den (singletonParameter B s) ≠ 0 := by
    simpa only [hQden] using Q.den_ne_zero
  rw [hQden]
  exact hprod.comp_singletonParameter B σ hne

end Quotients

/-- Inversion product denominators follow from the distributional realization of the
irreducible admissible blocks as quotients of principal series. -/
def InversionDenominatorReduction : Prop :=
  PrincipalSeriesDistributionQuotient → InversionDenominatorStatement

/-- Transfer the real and complex singleton presentations to the block quotients and
normalize the resulting families. -/
theorem inversionDenominator_of_distributionQuotient : InversionDenominatorReduction := by
  intro hprincipal
  constructor
  · intro a N B π hπ σ
    obtain ⟨P, hP, hprod⟩ :=
      exists_unnormalizedPresentation_with_denominator_of_distributionQuotient
        hprincipal.1 inducedDistributionQuotient.1 GLOneBlock.isSmoothCharacter_real
        (fun μ _ πt hπt τ => by
          choose d hmem hchar using fun l => exists_realCharacterData_of_block (πt l) (hπt l)
          obtain ⟨Q, hQ, hQden⟩ := exists_real_singleton_strictConePresentation_with_denominator
            μ d (fun l => (hπt l).2) hchar hmem τ
          exact ⟨Q, hQ.isUnnormalizedPresentation, hQden⟩)
        (realParameterSystem.selfDualMeasure a) B π hπ σ
    obtain ⟨ds, hds⟩ := exists_realBlockParameters hπ
    obtain ⟨Q, hQ, d, hd, hQden⟩ := exists_normalizedPresentation_with_denominator hds hP hprod
      (realPairEpsilon_differentiable a)
      (exists_normalizingNumerator_ne_zero
        (fun xs ys z hz => realPairLFactorRightHalfPlaneRegularity xs ys z hz) σ ds)
    exact ⟨Q, d, hQ, hd, hQden⟩
  · intro a N B π hπ σ
    obtain ⟨P, hP, hprod⟩ :=
      exists_unnormalizedPresentation_with_denominator_of_distributionQuotient
        hprincipal.2 inducedDistributionQuotient.2 GLOneBlock.isSmoothCharacter_complex
        (fun μ _ πt hπt τ => by
          choose d hmem hchar using fun l => exists_complexCharacterData_of_block (πt l) (hπt l)
          obtain ⟨Q, hQ, hQden⟩ := exists_complex_singleton_strictConePresentation_with_denominator
            μ d (fun l => (hπt l).2) hchar hmem τ
          exact ⟨Q, hQ.isUnnormalizedPresentation, hQden⟩)
        (complexParameterSystem.selfDualMeasure a) B π hπ σ
    obtain ⟨ds, hds⟩ := exists_complexBlockParameters hπ
    obtain ⟨Q, hQ, d, hd, hQden⟩ := exists_normalizedPresentation_with_denominator hds hP hprod
      (complexPairEpsilon_differentiable a)
      (exists_normalizingNumerator_ne_zero
        (fun xs ys z hz => complexPairLFactorRightHalfPlaneRegularity xs ys z hz) σ ds)
    exact ⟨Q, d, hQ, hd, hQden⟩

end Langlands.NormalizedIntertwining.Archimedean
