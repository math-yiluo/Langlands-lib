import Langlands.Global.GeneralLinearResidualBlockSwapFiniteNormalizedValue
import Langlands.Representation.NormalizedIntertwining.CocycleGammaLeviReduction

/-! # Normalized local identities at the finite places of the block swap -/

noncomputable section

universe u

set_option autoImplicit false

namespace Langlands.Global.CuspidalPairEisenstein

open Langlands.Automorphic FiniteAdelicGL
open CompletionPadic (padicField)
open Langlands.Global.GeneralLinearResidual (blockSwapFiniteRationalAddCommGroup
  blockSwapFiniteContinuousAddCommGroup blockSwapFiniteSmoothAddCommGroup
  blockSwapFiniteFormsAddCommGroup blockSwapFiniteLocalSpaceAddCommGroup)

open private padicSmooth modulusScaling from
  Langlands.Global.Factors.CuspidalPairEisensteinPadicSemilocalIntertwining
open MeasureTheory


attribute [local instance] blockSwapFiniteRationalAddCommGroup blockSwapFiniteContinuousAddCommGroup
  blockSwapFiniteSmoothAddCommGroup blockSwapFiniteFormsAddCommGroup
  blockSwapFiniteLocalSpaceAddCommGroup

variable {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {r : ℕ}
  {T : CuspidalOperatorRealization F r}

private local instance (v : FinitePlace F) : MeasurableSpace (FiniteCompletion F v) := borel _
private local instance (v : FinitePlace F) : BorelSpace (FiniteCompletion F v) := ⟨rfl⟩
private local instance (v : FinitePlace F) : SecondCountableTopology (FiniteCompletion F v) :=
  finiteCompletion_secondCountableTopology F v
private local instance (v : FinitePlace F) : LocallyCompactSpace (FiniteCompletion F v) :=
  (isCompact_adicCompletionIntegers F v).locallyCompactSpace_of_mem_nhds_of_addGroup
    ((Valued.isOpen_valuationSubring _).mem_nhds (v.adicCompletionIntegers F).zero_mem)

set_option quotPrecheck false in
local notation "canonRep" v:max k:max P:max h:max =>
  @CategoryTheory.ObjectProperty.FullSubcategory.mk _ _
    (@smoothRepProperty ℂ (Langlands.GeneralLinear k (padicField v).Carrier) _ _
      ((padicField v).canonicalTopologicalData.generalLinearTopology k)) P h

/-- The local factor at `v` of a spectral presentation, read for the canonical topology, is
equivalent to the local component. -/
theorem nonempty_canonRep_equiv_localComponent {n : ℕ} {S : CuspidalOperatorRealization F n}
    (D : CuspidalSpectralPresentation.{u, u} S) (v : FinitePlace F) :
    letI := (padicField v).canonicalTopologicalData.topology
    Nonempty ((SmoothRep.representation (canonRep v (n + 1) (D.localFactor v).obj
      (padicSmooth v (D.localFactor v)))).Equiv (D.localComponent v).representation) := by
  let := (padicField v).canonicalTopologicalData.topology
  have e := D.presentation.localComponentEquiv D.finiteSlice.nonzero v
  have e' : Representation.Equiv (D.localFactor v).obj.ρ (D.localComponent v).representation := e
  exact ⟨e'⟩

set_option maxHeartbeats 1000000 in
/-- The local factor at `v` of a spectral presentation with irreducible admissible local
component has a central character, for the canonical topology. -/
theorem exists_hasScalarCharacter_canonRep {n : ℕ} {S : CuspidalOperatorRealization F n}
    (D : CuspidalSpectralPresentation.{u, u} S) (v : FinitePlace F)
    (hI : (D.localComponent v).IsIrreducible) (hA : (D.localComponent v).IsAdmissible) :
    letI := (padicField v).canonicalTopologicalData.topology
    ∃ ω : (padicField v).Carrierˣ →* ℂˣ, Classification.HasScalarCharacter
      (SmoothRep.representation (canonRep v (n + 1) (D.localFactor v).obj
        (padicSmooth v (D.localFactor v)))) GeneralLinear.scalar ω := by
  let := (padicField v).canonicalTopologicalData.topology
  obtain ⟨e⟩ := nonempty_canonRep_equiv_localComponent D v
  have hi := Langlands.Clifford.isIrreducible_of_equiv e.symm hI
  have hA' := (D.localComponent v).isAdmissible_canonical_iff.mpr hA
  have ha := (Langlands.isAdmissible_iff_of_equiv e).mpr hA'
  exact Langlands.NormalizedIntertwining.exists_hasScalarCharacter_of_irreducible _ hi ha

variable {t : ℕ} {Td : CuspidalOperatorRealization F r} {T' Td' : CuspidalOperatorRealization F t}
  {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)}
  {P : CuspidalSpectralPresentation.{u, u} T} {P' : CuspidalSpectralPresentation.{u, u} T'}
  {Pd : CuspidalSpectralPresentation.{u, u} Td} {Pd' : CuspidalSpectralPresentation.{u, u} Td'}

/-- The normalizing numerator of the interchange of the two blocks at the finite place `v`, for
the pair `L`-polynomial of the factor choice `e`, at the balanced parameter of `s`. -/
def finiteBlockSwapNormalizingNumerator {h : CuspidalPairFunctionalEquation.HasIrreducibleAdmissibleComponents P}
    {h' : CuspidalPairFunctionalEquation.HasIrreducibleAdmissibleComponents P'}
    {hd : CuspidalPairFunctionalEquation.HasIrreducibleAdmissibleComponents Pd}
    {hd' : CuspidalPairFunctionalEquation.HasIrreducibleAdmissibleComponents Pd'}
    (e : CuspidalPairFunctionalEquation.FinitePairFactorChoice ψ P P' Pd Pd' h h' hd hd')
    (v : FinitePlace F) (s : ℂ) : ℂ :=
  Langlands.NormalizedIntertwining.normalizingNumerator (padicField v).canonicalTopologicalData
    (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2)) (fun _ _ => e.lPolynomial v)
    (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s)

/-- The normalizing denominator of the interchange of the two blocks at the finite place `v`, for
the pair `L`-polynomial and `ε`-factor of the factor choice `e`, at the balanced parameter of
`s`. -/
def finiteBlockSwapNormalizingDenominator
    {h : CuspidalPairFunctionalEquation.HasIrreducibleAdmissibleComponents P}
    {h' : CuspidalPairFunctionalEquation.HasIrreducibleAdmissibleComponents P'}
    {hd : CuspidalPairFunctionalEquation.HasIrreducibleAdmissibleComponents Pd}
    {hd' : CuspidalPairFunctionalEquation.HasIrreducibleAdmissibleComponents Pd'}
    (e : CuspidalPairFunctionalEquation.FinitePairFactorChoice ψ P P' Pd Pd' h h' hd hd')
    (v : FinitePlace F) (s : ℂ) : ℂ :=
  Langlands.NormalizedIntertwining.normalizingDenominator (padicField v).canonicalTopologicalData
    (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2)) (fun _ _ => e.lPolynomial v)
    (fun _ _ => e.epsilon v) (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s)

/-- A nonzero polynomial `L` does not vanish at `q^{-(1+s)}` once `Re s` is large, for `q > 1`:
the nonzero roots of `L` lie outside a disc around `0`, and `|q^{-(1+s)}| = q^{-(1+Re s)}` tends
to `0`. -/
theorem exists_eval_spectralPoint_one_add_ne_zero {L : Polynomial ℂ} (hL : L ≠ 0) {q : ℕ}
    (hq : 1 < q) :
    ∃ M : ℝ, ∀ s : ℂ, M < s.re → L.eval (RankinSelberg.spectralPoint q (1 + s)) ≠ 0 := by
  have hS : {y : ℂ | y ≠ 0 ∧ L.IsRoot y}.Finite :=
    (Polynomial.finite_setOfPred_isRoot hL).subset fun y hy => hy.2
  have h0 : (0 : ℂ) ∈ {y : ℂ | y ≠ 0 ∧ L.IsRoot y}ᶜ := fun h => h.1 rfl
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hS.isClosed.isOpen_compl 0 h0
  have hq' : (1 : ℝ) < q := by exact_mod_cast hq
  have ht : Filter.Tendsto (fun x : ℝ => (q : ℝ) ^ (-(1 + x))) Filter.atTop (nhds 0) :=
    (tendsto_rpow_atBot_of_base_gt_one _ hq').comp
      (Filter.tendsto_neg_atTop_atBot.comp
        (Filter.tendsto_atTop_add_const_left _ 1 Filter.tendsto_id))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (ht.eventually (gt_mem_nhds hδ))
  refine ⟨M, fun s hs hroot => ?_⟩
  have hy0 : RankinSelberg.spectralPoint q (1 + s) ≠ 0 :=
    RankinSelberg.spectralPoint_ne_zero_of_pos (by omega) _
  have hmem : RankinSelberg.spectralPoint q (1 + s) ∈ Metric.ball (0 : ℂ) δ := by
    rw [Metric.mem_ball, dist_zero_right, RankinSelberg.spectralPoint,
      Complex.norm_natCast_cpow_of_pos (by omega)]
    have h := hM s.re hs.le
    simpa using h
  exact hball hmem ⟨hy0, hroot⟩

/-- The only inversion of the interchange of two blocks is `(0, 1)`. -/
theorem permutationInversions_blockSwap :
    GeneralLinear.permutationInversions 2 (Equiv.swap (0 : Fin 2) (1 : Fin 2)) =
      {((0 : Fin 2), (1 : Fin 2))} := by
  decide

/-- The finite normalizing numerator does not vanish once `Re s` is large, when the pair
`L`-polynomial of the factor choice at `v` is nonzero. -/
theorem exists_finiteBlockSwapNormalizingNumerator_ne_zero
    {h : CuspidalPairFunctionalEquation.HasIrreducibleAdmissibleComponents P}
    {h' : CuspidalPairFunctionalEquation.HasIrreducibleAdmissibleComponents P'}
    {hd : CuspidalPairFunctionalEquation.HasIrreducibleAdmissibleComponents Pd}
    {hd' : CuspidalPairFunctionalEquation.HasIrreducibleAdmissibleComponents Pd'}
    (e : CuspidalPairFunctionalEquation.FinitePairFactorChoice ψ P P' Pd Pd' h h' hd hd')
    (v : FinitePlace F) (hL : e.lPolynomial v ≠ 0) :
    ∃ M : ℝ, ∀ s : ℂ, M < s.re → finiteBlockSwapNormalizingNumerator e v s ≠ 0 := by
  have hex := exists_eval_spectralPoint_one_add_ne_zero hL
    (padicField v).canonicalTopologicalData.residueCardinality_gt_one
  obtain ⟨M, hM⟩ := hex
  refine ⟨M, fun s hs => ?_⟩
  rw [finiteBlockSwapNormalizingNumerator, Langlands.NormalizedIntertwining.normalizingNumerator,
    permutationInversions_blockSwap, Finset.prod_singleton]
  have hpt : 1 + Langlands.NormalizedIntertwining.balancedTwoBlockParameter s 0 -
      Langlands.NormalizedIntertwining.balancedTwoBlockParameter s 1 = 1 + s := by
    simp only [Langlands.NormalizedIntertwining.balancedTwoBlockParameter]
    simp
    ring
  rw [hpt]
  exact hM s hs

set_option maxHeartbeats 4000000 in
/-- **Finite places, from the factor choice.** For spectral presentations `D` of `T` and `Dd` of
the dual realization of `T'` with irreducible admissible local components at `v`, and the local
data `e` of a finite pair factor choice, there are rational families `Q₀`, `Q`, a nonzero
constant `c` and `a` such that `Q₀` presents the unnormalized and `Q` the normalized operator of
the block swap with the pair factors and self-dual measure of `e`
(`IsNormalizedPresentationWith`), the denominator of `Q` does not vanish at `b s` for `Re s > a`,
and for `Re s > a` Shahidi's operator for a measure `μ` equal to the product of the self-dual
measure of `e` satisfies the cleared identity against the normalized value of `Q`, with the pair
`L`-polynomial and `ε`-factor of `e` at `v`. -/
theorem exists_localFactor_blockSwap_normalizedValue (D : CuspidalSpectralPresentation.{u, u} T)
    {h : CuspidalPairFunctionalEquation.HasIrreducibleAdmissibleComponents D}
    {h' : CuspidalPairFunctionalEquation.HasIrreducibleAdmissibleComponents P'}
    {hd : CuspidalPairFunctionalEquation.HasIrreducibleAdmissibleComponents Pd}
    {hd' : CuspidalPairFunctionalEquation.HasIrreducibleAdmissibleComponents Pd'}
    (e : CuspidalPairFunctionalEquation.FinitePairFactorChoice ψ D P' Pd Pd' h h' hd hd')
    (Dd : CuspidalSpectralPresentation.{u, u} (dualRealization T')) (v : FinitePlace F)
    (hI : (Dd.localComponent v).IsIrreducible) (hA : (Dd.localComponent v).IsAdmissible)
    (μ : Measure (Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v))) [μ.IsAddHaarMeasure]
    (hμ : HEq μ (@RankinSelberg.rectangularMeasure _ _
      (padicField v).canonicalTopologicalData.topology
      (@borel _ (padicField v).canonicalTopologicalData.topology) (e.measure v) (t + 1) (r + 1))) :
    ∃ (Q₀ Q : letI := (padicField v).canonicalTopologicalData.topology
      Langlands.NormalizedIntertwining.RationalFamily
        (Classification.twoBlockFactors (Nat.succ_pos r) (Nat.succ_pos t)
          (canonRep v (r + 1) (D.localFactor v).obj (padicSmooth v (D.localFactor v)))
          (canonRep v (t + 1) (Dd.localFactor v).obj (padicSmooth v (Dd.localFactor v))))
        (Langlands.NormalizedIntertwining.permutedBlocks (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2))
          (Classification.twoBlockFactors (Nat.succ_pos r) (Nat.succ_pos t)
            (canonRep v (r + 1) (D.localFactor v).obj (padicSmooth v (D.localFactor v)))
            (canonRep v (t + 1) (Dd.localFactor v).obj (padicSmooth v (Dd.localFactor v)))))
        id (Langlands.NormalizedIntertwining.permutedParameter
          (Equiv.swap (0 : Fin 2) 1 : Equiv.Perm (Fin 2))))
      (c : ℂ) (a : ℝ),
      (letI := (padicField v).canonicalTopologicalData.topology;
        Langlands.NormalizedIntertwining.IsNormalizedPresentationWith.{u, u} (padicField v)
          (e.additive v) ⟨e.measure v, e.measure_spec v⟩ (Equiv.swap (0 : Fin 2) 1)
          (Classification.twoBlockFactors (Nat.succ_pos r) (Nat.succ_pos t)
            (canonRep v (r + 1) (D.localFactor v).obj (padicSmooth v (D.localFactor v)))
            (canonRep v (t + 1) (Dd.localFactor v).obj (padicSmooth v (Dd.localFactor v))))
          (fun _ _ => e.lPolynomial v) (fun _ _ => e.epsilon v) Q₀ Q) ∧
      c ≠ 0 ∧ ∀ s : ℂ, a < s.re →
      Q.IsRegularAt (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s) ∧
      ∀ (f : (padicField v).canonicalTopologicalData.shahidiSourceDomain (Nat.succ_pos r)
          (Nat.succ_pos t) s (SmoothRep.representation (D.localFactor v))
          (SmoothRep.representation (Dd.localFactor v)) μ)
        (g : FiniteLocalGL F (r + 1 + (t + 1)) v),
        (finiteBlockSwapNormalizingDenominator e v s *
            Q.denAt (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s)) •
          Shahidi.pairFlip.symm ((padicField v).canonicalTopologicalData.shahidiTargetEval
            (Nat.succ_pos r) (Nat.succ_pos t) s
            (SmoothRep.representation (D.localFactor v)) (SmoothRep.representation (Dd.localFactor v))
            ((padicField v).canonicalTopologicalData.shahidiIntertwining (Nat.succ_pos r)
              (Nat.succ_pos t) s (SmoothRep.representation (D.localFactor v))
              (SmoothRep.representation (Dd.localFactor v)) (modulusScaling v μ)
              (padicSmooth v (D.localFactor v)) (padicSmooth v (Dd.localFactor v)) f) g) =
        (c * finiteBlockSwapNormalizingNumerator e v s) •
          Shahidi.pairFlip.symm (padicNormalizedValue v (D.localFactor v).obj
            (Dd.localFactor v).obj (padicSmooth v (D.localFactor v))
            (padicSmooth v (Dd.localFactor v)) Q s g f.val) := by
  let := (padicField v).canonicalTopologicalData.topology
  have he₀ := nonempty_canonRep_equiv_localComponent D v
  have he₁ := nonempty_canonRep_equiv_localComponent Dd v
  obtain ⟨e₀⟩ := he₀
  obtain ⟨e₁⟩ := he₁
  have hex := GeneralLinearResidual.exists_finiteBlockSwapNormalizationData e Dd v hI hA
    (canonRep v (r + 1) (D.localFactor v).obj (padicSmooth v (D.localFactor v)))
    (canonRep v (t + 1) (Dd.localFactor v).obj (padicSmooth v (Dd.localFactor v))) e₀ e₁
  obtain ⟨Q₀, Q', hQ⟩ := hex
  have hLe := hQ.1
  have hP₀ := hQ.2.1
  -- `Q₀` is regular on the balanced line far to the right.
  have hreg₀ : ∃ c₀ : ℝ, ∀ s : ℂ, c₀ < s.re →
      Q₀.IsRegularAt (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s) := by
    obtain ⟨c₀, hc₀⟩ := hP₀
    refine ⟨c₀, fun s hs => (hc₀ _ fun ij hij => ?_).1⟩
    have hij' : ij ∈ ({((0 : Fin 2), (1 : Fin 2))} : Finset (Fin 2 × Fin 2)) := by
      rw [← permutationInversions_blockSwap]
      exact hij
    rw [Finset.mem_singleton] at hij'
    subst hij'
    simp only [Langlands.NormalizedIntertwining.balancedTwoBlockParameter]
    simpa using hs
  have hL : e.lPolynomial v ≠ 0 := hLe.ne_zero ((0 : Fin 2), (1 : Fin 2)) (by
    change ((0 : Fin 2), (1 : Fin 2)) ∈ GeneralLinear.permutationInversions 2
      (Equiv.swap (0 : Fin 2) 1)
    rw [permutationInversions_blockSwap]
    exact Finset.mem_singleton_self _)
  have hnn := exists_finiteBlockSwapNormalizingNumerator_ne_zero e v hL
  obtain ⟨M, hM⟩ := hnn
  obtain ⟨c₀, hc₀⟩ := hreg₀
  have hden : ∀ s : ℂ, max M c₀ < s.re →
      Langlands.NormalizedIntertwining.regularEval (padicField v).canonicalTopologicalData
        (Langlands.NormalizedIntertwining.normalizingNumeratorRegularOfPairFactors
          (padicField v).canonicalTopologicalData (Equiv.swap (0 : Fin 2) 1)
          (fun _ _ => e.lPolynomial v) * Q₀.den)
        (Langlands.NormalizedIntertwining.balancedTwoBlockParameter s) ≠ 0 := by
    intro s hs
    rw [Langlands.NormalizedIntertwining.regularEval_mul,
      Langlands.NormalizedIntertwining.regularEval_normalizingNumeratorRegularOfPairFactors]
    exact mul_ne_zero (hM s (lt_of_le_of_lt (le_max_left _ _) hs))
      (hc₀ s (lt_of_le_of_lt (le_max_right _ _) hs))
  have hwit : ∃ x, Langlands.NormalizedIntertwining.regularEval
      (padicField v).canonicalTopologicalData
      (Langlands.NormalizedIntertwining.normalizingNumeratorRegularOfPairFactors
        (padicField v).canonicalTopologicalData (Equiv.swap (0 : Fin 2) 1)
        (fun _ _ => e.lPolynomial v) * Q₀.den) x ≠ 0 :=
    ⟨_, hden ((max M c₀ + 1 : ℝ) : ℂ) (by simp)⟩
  let Q := Q₀.rescale
    (Langlands.NormalizedIntertwining.normalizingNumeratorRegularOfPairFactors
      (padicField v).canonicalTopologicalData (Equiv.swap (0 : Fin 2) 1)
      (fun _ _ => e.lPolynomial v))
    (Langlands.NormalizedIntertwining.normalizingDenominatorRegularOfPairFactors
      (padicField v).canonicalTopologicalData (Equiv.swap (0 : Fin 2) 1)
      (fun _ _ => e.lPolynomial v) (fun _ _ => e.epsilon v)) hwit
  have hQ' : Langlands.NormalizedIntertwining.IsNormalizedPresentationWith.{u, u} (padicField v)
      (e.additive v) ⟨e.measure v, e.measure_spec v⟩ (Equiv.swap (0 : Fin 2) 1)
      (Classification.twoBlockFactors (Nat.succ_pos r) (Nat.succ_pos t)
        (canonRep v (r + 1) (D.localFactor v).obj (padicSmooth v (D.localFactor v)))
        (canonRep v (t + 1) (Dd.localFactor v).obj (padicSmooth v (Dd.localFactor v))))
      (fun _ _ => e.lPolynomial v) (fun _ _ => e.epsilon v) Q₀ Q := by
    refine ⟨hLe, hQ.2.1, fun s => ?_⟩
    rw [Langlands.NormalizedIntertwining.RationalFamily.rescale_num,
      Langlands.NormalizedIntertwining.RationalFamily.rescale_denAt,
      Langlands.NormalizedIntertwining.regularEval_normalizingNumeratorRegularOfPairFactors,
      Langlands.NormalizedIntertwining.regularEval_normalizingDenominatorRegularOfPairFactors,
      smul_smul]
  have hc₀' := exists_hasScalarCharacter_canonRep D v (h v).1 (h v).2
  have hc₁ := exists_hasScalarCharacter_canonRep Dd v hI hA
  obtain ⟨ω₀, hω₀⟩ := hc₀'
  obtain ⟨ω₁, hω₁⟩ := hc₁
  have hω : ∀ i : Fin 2, Classification.HasScalarCharacter
      (Classification.twoBlockFactors (Nat.succ_pos r) (Nat.succ_pos t)
        (canonRep v (r + 1) (D.localFactor v).obj (padicSmooth v (D.localFactor v)))
        (canonRep v (t + 1) (Dd.localFactor v).obj (padicSmooth v (Dd.localFactor v)))
        i).representation GeneralLinear.scalar (![ω₀, ω₁] i) := by
    intro i
    fin_cases i
    · exact hω₀
    · exact hω₁
  have hval := exists_localFactor_blockSwap_normalized D Dd v _ _ ![ω₀, ω₁] _ _ Q₀ Q hω hQ' μ hμ
  obtain ⟨a, ha⟩ := hval
  refine ⟨Q₀, Q, _, max a (max M c₀), hQ', inv_ne_zero (pow_ne_zero _ (Units.ne_zero _)),
    fun s hs => ⟨?_, ha s (lt_of_le_of_lt (le_max_left _ _) hs)⟩⟩
  change Langlands.NormalizedIntertwining.RationalFamily.denAt Q _ ≠ 0
  rw [Langlands.NormalizedIntertwining.RationalFamily.rescale_denAt]
  have hd := hden s (lt_of_le_of_lt (le_max_right _ _) hs)
  rw [Langlands.NormalizedIntertwining.regularEval_mul] at hd
  exact hd

end Langlands.Global.CuspidalPairEisenstein
