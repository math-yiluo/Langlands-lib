import Langlands.Global.RankinSelberg.RectangleTateProof

noncomputable section
universe u
open NumberField MeasureTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

namespace Langlands.Global.RankinSelbergGlobal.RectangleTate

open Langlands.Global Langlands.Global.CompletionPadic

open scoped Classical

attribute [local instance] completionMeasurableSpace completionBorelSpace
  completionSecondCountable completionLocallyCompact

/-- The product of self-dual local measures gives the adelic fundamental domain mass one.
The finite measures are taken in the completion topology. -/
theorem selfDual_archVolume_mul_prod_eq_one {F : Type u} [Field F] [NumberField F]
    (ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F))
    (hdiag : ∀ x : F, ψ (algebraMap F (Adeles F) x) = 1)
    (S : Finset (FinitePlace F)) (hsupp : FunctionalEquationComparison.FiniteAdditiveSupport ψ S)
    (aR : {v : InfinitePlace F // v.IsReal} → ℝˣ)
    (haR : ∀ v, HeckeFunctionalEquation.IsRealAdditiveComponent ψ v.1 v.2 (aR v))
    (aC : {v : InfinitePlace F // v.IsComplex} → ℂˣ)
    (haC : ∀ v, HeckeFunctionalEquation.IsComplexAdditiveComponent ψ v.1 v.2 (aC v))
    (ψv : ∀ v : FinitePlace F, Correspondence.NontrivialAdditiveCharacter (padicField v))
    (hψv : ∀ v, ClassFieldTheory.Global.RelativeWeilGroup.IsCanonicalFiniteAdditiveComponent
      ψ v (ψv v))
    (μ : ∀ v : FinitePlace F, LocalFactor.PadicAbelian.SelfDualHaar (topologicalData v)
      (FunctionalEquationComparison.RelativeWeilEngine.ofCanonicalCharacter v (ψv v))) :
    (Measure.pi fun v => (ArchimedeanLocal.realSelfDualMeasure (aR v)).measure).prod
        (Measure.pi fun w => (ArchimedeanLocal.complexSelfDualMeasure (aC w)).measure)
        (archDomain F) * ∏ v : S, (μ v.1).val.measure (v.1.adicCompletionIntegers F) = 1 := by
  set ψf : ∀ v : FinitePlace F, @HarmonicAnalysis.UnitaryAdditiveCharacter (padicField v).Carrier _
      (topologicalData v).topology :=
    fun v => FunctionalEquationComparison.RelativeWeilEngine.ofCanonicalCharacter v (ψv v)
    with hψf
  have hf : ∀ v, HeckeFunctionalEquation.IsFiniteAdditiveComponent ψ v (ψf v) :=
    fun v x => hψv v x
  let ν : ∀ v : S, Measure (FiniteCompletion F v.1) := fun v => (μ v.1).val.measure
  have hν : ∀ v : S, (ν v).IsAddHaarMeasure := fun v => (μ v.1).val.isAddHaar
  -- the additive conductors vanish outside `S`
  have hcond : ∀ v ∉ S, (topologicalData v).additiveConductor (ψf v) = 0 := by
    intro v hv
    obtain ⟨ψz, hz, hz0⟩ := hsupp v hv
    rw [← hz0]
    refine CuspidalPairFunctionalEquation.additiveConductor_congr
      (topologicalData_eq_canonicalTopologicalData v) (ψf v) ψz ?_
    refine DFunLike.ext _ _ fun x => ?_
    exact (hψv v x).trans (hz x).symm
  let n : FinitePlace F →₀ ℤ := Finsupp.onFinset S
    (fun v => (topologicalData v).additiveConductor (ψf v)) (fun v hv => by
      by_contra h
      exact hv (hcond v h))
  have hn : ∀ v, (topologicalData v).additiveConductor (ψf v) = n v := fun _ => rfl
  have hnS : n.support ⊆ S := Finsupp.support_onFinset_subset
  -- Tamagawa normalization
  have htam := Hecke.mixedGaussianConst_mul_covolume_mul_prod_latticeMass
    (fun v => (aR v).ne_zero) (fun v => (aC v).ne_zero)
    (HeckeFunctionalEquation.additiveProductFormula_of_global ψ hdiag ψf hf aR haR aC haC)
    n hn μ 0 S (by simp) hnS
  set lm : FinitePlace F → ℝ := fun w =>
    Hecke.latticeMass (topologicalData w) (ψf w) (μ w) ((0 : FinitePlace F →₀ ℤ) w) with hlm_def
  have htam' : Hecke.mixedGaussianConst (fun v => (aR v : ℝ)) (fun w => (aC w : ℂ)) *
      ZLattice.covolume (mixedEmbedding.idealLattice F (integerIdeal F)) * ∏ v ∈ S, lm v = 1 :=
    htam
  have hset : ∀ v : S, ((topologicalData v.1).additiveLattice ((0 : FinitePlace F →₀ ℤ) v.1) :
      Set (FiniteCompletion F v.1)) = (v.1.adicCompletionIntegers F : Set _) := by
    intro v
    ext x
    simp only [Finsupp.coe_zero, Pi.zero_apply, SetLike.mem_coe]
    exact Hecke.mem_additiveLattice_zero_iff v.1 x
  have hlm : ∀ v : S, lm v.1 = (ν v (v.1.adicCompletionIntegers F)).toReal := by
    intro v
    show ((μ v.1).val.measure ((topologicalData v.1).additiveLattice _ : Set _)).toReal = _
    rw [hset v]
    rfl
  have hfin : ∀ v : S, ν v (v.1.adicCompletionIntegers F) ≠ ∞ :=
    fun v => (isCompact_adicCompletionIntegers F v.1).measure_lt_top.ne
  have hκ0 : 0 ≤ Hecke.mixedGaussianConst (fun v => (aR v : ℝ)) (fun w => (aC w : ℂ)) :=
    mul_nonneg (Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _)
      (Finset.prod_nonneg fun _ _ => by positivity)
  have hnorm : (Measure.pi fun v => (ArchimedeanLocal.realSelfDualMeasure (aR v)).measure).prod
        (Measure.pi fun w => (ArchimedeanLocal.complexSelfDualMeasure (aC w)).measure)
        (archDomain F) * ∏ v, ν v (v.1.adicCompletionIntegers F) = 1 := by
    rw [archVolume aR aC]
    have hprod : ∏ v : S, ν v (v.1.adicCompletionIntegers F) = ∏ v : S, ENNReal.ofReal (lm v.1) :=
      Finset.prod_congr rfl fun v _ => by rw [hlm v, ENNReal.ofReal_toReal (hfin v)]
    rw [hprod, ← ENNReal.ofReal_prod_of_nonneg (fun v _ => by rw [hlm v]; exact ENNReal.toReal_nonneg),
      ← ENNReal.ofReal_mul (mul_nonneg hκ0 (ZLattice.covolume_pos _ _).le),
      Finset.prod_coe_sort S lm, htam', ENNReal.ofReal_one]
  exact hnorm

end Langlands.Global.RankinSelbergGlobal.RectangleTate
