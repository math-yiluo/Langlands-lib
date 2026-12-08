import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexSingletonNormalizedSwap
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointDenominator
import Langlands.Representation.NormalizedIntertwining.Archimedean.EntireDensity
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizePresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonAdjacentGeometry

/-! # Denominators in the parameter difference for adjacent discrete series swaps -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean

/-- Scalar normalization of an adjacent swap preserves dependence of its
denominator on the exchanged parameter difference. -/
theorem exists_normalized_adjacentPresentation_of_den
    {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F} {a : Fˣ}
    {N : ℕ} {B : BlockShape N} {π : Blocks F B} {i j : Fin B.length}
    (hij : i.val + 1 = j.val) {ds : Fin B.length → List S.Param}
    (hds : IsBlockParameters S π ds)
    {U : MeromorphicFamily π (permutedBlocks (Equiv.swap i j) π) id
      (permutedParameter (Equiv.swap i j))}
    (hU : IsUnnormalizedPresentation (S.selfDualMeasure a) (Equiv.swap i j) π U)
    {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hden : ∀ t, U.den t = f (t i - t j))
    (hε : ∀ xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (hzero : normalizingNumerator S (Equiv.swap i j) ds 0 ≠ 0) :
    ∃ (P : MeromorphicFamily π (permutedBlocks (Equiv.swap i j) π) id
        (permutedParameter (Equiv.swap i j))) (d : ℂ → ℂ),
      IsNormalizedPresentation S a (Equiv.swap i j) π P ∧ Differentiable ℂ d ∧
      ∀ t, P.den t = d (t i - t j) := by
  have hopen : IsOpen {t | normalizingNumerator S (Equiv.swap i j) ds t ≠ 0} :=
    isOpen_ne_fun (normalizingNumerator_differentiable _ ds).continuous continuous_const
  obtain ⟨t, hreg, hnum⟩ :=
    (dense_ne_zero_of_differentiable U.den_differentiable U.den_ne_zero).exists_mem_open
      hopen ⟨0, hzero⟩
  have h : ∃ t, normalizingNumerator S (Equiv.swap i j) ds t ≠ 0 ∧ U.IsRegularAt t :=
    ⟨t, hnum, hreg⟩
  let L := S.pairL (ds i) ((ds j).map S.dual)
  let d (z : ℂ) := L.denominator (1 + z) * f z
  refine ⟨normalizePresentation U hε h, d, normalizePresentation_isNormalized hds hU hε h,
    (L.entire.comp (differentiable_id.const_add 1)).mul hf, fun t => ?_⟩
  change normalizingNumerator S (Equiv.swap i j) ds t * U.den t = d (t i - t j)
  rw [hden, normalizingNumerator, permutationInversions_adjacentSwap hij, Finset.prod_singleton]
  simp only [d, L, add_sub_assoc]

/-- Over `ℂ`, a discrete series block is a singleton. The character swap
presentation and its scalar normalization both have entire root denominators. -/
theorem discreteSeriesAdjacentRootPresentation_complex :
    DiscreteSeriesAdjacentRootPresentationFor ℂ complexParameterSystem := by
  intro a N B π hπ
  choose x hx hd hparam he using fun k => (hπ k).2
  have hB : B = BlockShape.singletons N := eq_singletons_of_size_one fun k => by
    have h := (show IsComplexLanglandsParameter (π k) [hx k] from hd k).1
    exact h.symm
  subst B
  intro i j hij
  choose c hmem hχ using fun k => exists_complexCharacterData_of_block (π k) (hπ k).1
  obtain ⟨U, hU, hUden⟩ := exists_complex_adjacentPresentation_of_weight hij.symm c hχ hmem
    (complexParameterSystem.selfDualMeasure a)
  let f (z : ℂ) := ComplexRankOneMoments.chartRegularizer
    ((c i).weight - (c j).weight).natAbs (z + (c i).exponent - (c j).exponent)
  have hf : Differentiable ℂ f := Complex.differentiable_one_div_Gamma.comp
    (((differentiable_id.add_const _).sub_const _).add_const _)
  let ds (k : Fin N) : List complexParameterSystem.Param := [hx k]
  have htemp : ∀ k p, p ∈ ds k → complexParameterSystem.exponentRe p = 0 := by
    intro k p hp
    obtain rfl := List.mem_singleton.mp hp
    exact hparam k
  exact exists_normalized_adjacentPresentation_of_den hij (ds := ds) hd hU hf
    (fun t => congrFun hUden t) (complexPairEpsilon_differentiable a)
    ((complexNormalizingFactors_ne_zero_of_tempered _ ds 0 htemp).1 (by simp))

end Langlands.NormalizedIntertwining.Archimedean
