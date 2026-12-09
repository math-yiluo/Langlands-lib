import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInversionHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscretePairTransfer
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteRefinedSwapScalars
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDiscreteInversionHolomorphy

/-! # Regularity at nonreal effective inversion differences -/

noncomputable section

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.LocalFactor.Archimedean
open private discreteSeries_normalizedHolomorphicAt_mul from
  Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesPointInversionHolomorphy
open private complexParameter_singleton_of_character_mem from
  Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexDiscreteSeriesAdjacentHolomorphyProof

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {F : Type} [RCLike F] [MeasurableSpace F] {S : ParameterSystem F}

/-- Holomorphy when each inversion satisfies the strict real bound or
the actual exponents have different imaginary parts. -/
def DiscreteSeriesOffRealRegularityFor (F : Type) [RCLike F] [MeasurableSpace F]
    (S : ParameterSystem F) (e : S.Param → ℂ) : Prop :=
  ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B) (d : Fin B.length → S.Param),
    (∀ i, (π i).IsIrreducibleAdmissible ∧ S.IsParameter (π i) [d i] ∧ S.IsDiscrete (d i)) →
    ∀ (σ : Equiv.Perm (Fin B.length)) (s : Fin B.length → ℂ),
    (∀ ij ∈ permutationInversions B.length σ,
      -1 < (s ij.1 - s ij.2).re ∨ (s ij.1 + e (d ij.1)).im ≠ (s ij.2 + e (d ij.2)).im) →
    IsNormalizedHolomorphicAt S a σ π s

private theorem offRealRegularityFor_of_adjacent [BorelSpace F]
    {e : S.Param → ℂ} (hI : InducedDeepConeIntegrabilityFor F)
    (hC : LengthAdditiveDiscreteSeriesCocycleFor F S)
    (hε : ∀ a xs ys, Differentiable ℂ (fun z => (S.pairEpsilon xs ys a z : ℂ)))
    (hNum : ∀ {l : ℕ} (σ : Equiv.Perm (Fin l)) (d : Fin l → S.Param),
      (∀ i, S.IsDiscrete (d i)) → normalizingNumerator S σ (fun i => [d i]) 0 ≠ 0)
    (hAdj : ∀ (a : Fˣ) (N : ℕ) (B : BlockShape N) (π : Blocks F B) (d : Fin B.length → S.Param),
      (∀ i, (π i).IsIrreducibleAdmissible ∧ S.IsParameter (π i) [d i] ∧ S.IsDiscrete (d i)) →
      ∀ (i j : Fin B.length), i.val + 1 = j.val → ∀ (s : Fin B.length → ℂ),
      (-1 < (s i - s j).re ∨ (s i + e (d i)).im ≠ (s j + e (d j)).im) →
      IsNormalizedHolomorphicAt S a (Equiv.swap i j) π s) :
    DiscreteSeriesOffRealRegularityFor F S e := by
  intro a N B π d hπ σ s hs
  generalize hk : permutationInversionCount B.length σ = k
  induction k using Nat.strong_induction_on generalizing B with
  | h k ih =>
    have hds : IsBlockParameters S π (fun i => [d i]) := fun i => (hπ i).2.1
    by_cases hσ : σ = 1
    · subst σ
      exact normalizedHolomorphicAt_one S a π s hds
    obtain ⟨i, j, hij, hd⟩ := PositiveSpherical.exists_adjacent_descent hσ
    let v := Equiv.swap i j
    let u := σ * v
    have huv : u * v = σ := by simp [u, v, mul_assoc]
    have hcount : permutationInversionCount B.length u + 1 = permutationInversionCount B.length σ :=
      permutationInversionCount_mul_simpleReflection hij.symm hd
    have hlen : permutationInversionCount B.length (u * v) =
        permutationInversionCount B.length u + permutationInversionCount B.length v := by
      rw [huv, show permutationInversionCount B.length v = 1 from
        permutationInversionCount_simpleReflection hij.symm, hcount]
    have hijlt : i < j := by omega
    have hpair : (i, j) ∈ permutationInversions B.length σ :=
      (mem_permutationInversions_iff _ _ _).mpr ⟨hijlt, hd⟩
    have hfirst := hAdj a N B π d hπ i j hij.symm s (hs _ hpair)
    have hdesc : permutationInversionCount B.length u < k := by omega
    let d' (l : Fin (permutedShape B v).length) := d (v⁻¹ l)
    have hs' (ab) (hab : ab ∈ permutationInversions B.length u) :
        -1 < (permutedParameter v s ab.1 - permutedParameter v s ab.2).re ∨
          (permutedParameter v s ab.1 + e (d' ab.1)).im ≠
          (permutedParameter v s ab.2 + e (d' ab.2)).im := by
      refine hs (v.symm ab.1, v.symm ab.2) ?_
      rw [← huv, (permutationInversions_mul_of_length_additive u v hlen).1]
      exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨ab, hab, rfl⟩)
    have hsecond := ih _ hdesc (B := permutedShape B v) (π := permutedBlocks v π) (d := d')
      (fun l => hπ (v⁻¹ l)) u (permutedParameter v s) hs' rfl
    have hdisc (i) : (π i).IsIrreducibleAdmissible ∧ ∃ x : ℝ, IsDiscreteSeriesBlock S (π i) x :=
      ⟨(hπ i).1, _, d i, (hπ i).2.1, (hπ i).2.2, rfl⟩
    exact huv ▸ discreteSeries_normalizedHolomorphicAt_mul hI hC (hε a)
      hdisc hlen hds (hNum _ d fun i => (hπ i).2.2) hfirst hsecond

private theorem gamma_ne_zero_of_im_ne_zero {z : ℂ} (hz : z.im ≠ 0) : Complex.Gamma z ≠ 0 :=
  Complex.Gamma_ne_zero fun n h => hz (by simpa using congrArg Complex.im h)

private theorem realBlockSupport_im (d : RealBlock) {z : ℂ} (hz : z ∈ realBlockSupport d) :
    z.im = (realBlockComplexExponent d).im := by
  cases d <;> simp only [realBlockSupport, List.mem_cons, List.mem_nil_iff, or_false] at hz
  · subst z
    rfl
  · rcases hz with rfl | rfl <;> simp [realBlockComplexExponent]

private theorem real_adjacent_regular_of_offReal (a : ℝˣ) (N : ℕ) (B : BlockShape N)
    (π : Blocks ℝ B) (d : Fin B.length → RealBlock)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ IsRealLanglandsParameter (π i) [d i])
    (i j : Fin B.length) (hij : i.val + 1 = j.val) (s : Fin B.length → ℂ)
    (hs : (s i + realBlockComplexExponent (d i)).im ≠ (s j + realBlockComplexExponent (d j)).im) :
    IsNormalizedHolomorphicAt realParameterSystem a (Equiv.swap i j) π s := by
  obtain ⟨U, hU, hUden⟩ := real_singleParameterSwap_presentation intertwiningMajorantIntegrability.1
    (realParameterSystem.selfDualMeasure a) B π d hπ hij.symm
  have hnum := (RealSwapRefinement.normalizingFactors_ne_zero_of_nonreal a (Equiv.swap i j) d s
    (fun p hp => by
      rw [permutationInversions_adjacentSwap hij, Finset.mem_singleton] at hp
      subst p
      simp only [RealSwapRefinement.difference, Complex.add_im, Complex.sub_im]
      intro he
      apply hs
      simp only [Complex.add_im]
      linarith)).1
  refine normalizedHolomorphicAt_of_unnormalized (fun i => (hπ i).2) hU
    (realPairEpsilon_differentiable a) ?_ hnum
  rw [MeromorphicFamily.IsRegularAt, hUden, realPairChartDenominator]
  apply Finset.prod_ne_zero_iff.mpr
  intro p _
  apply Finset.prod_ne_zero_iff.mpr
  intro q _
  let z := s i - s j + (realBlockSupport (d i)).get p - (realBlockSupport (d j)).get q
  have hz : z.im ≠ 0 := by
    intro he
    apply hs
    simp only [z, Complex.sub_im, Complex.add_im, realBlockSupport_im _ (List.get_mem ..)] at he
    simp only [Complex.add_im]
    linarith
  change RealRankOneMoments.chartRegularizer z ≠ 0
  apply mul_ne_zero <;> apply inv_ne_zero <;> apply gamma_ne_zero_of_im_ne_zero
  · rw [Complex.div_ofNat_im]
    exact div_ne_zero hz two_ne_zero
  · rw [Complex.div_ofNat_im, Complex.add_im, Complex.one_im, add_zero]
    exact div_ne_zero hz two_ne_zero

private theorem complex_adjacent_regular_of_offReal (a : ℂˣ) (N : ℕ) (B : BlockShape N)
    (π : Blocks ℂ B) (d : Fin B.length → ComplexCharacterData)
    (hπ : ∀ i, (π i).IsIrreducibleAdmissible ∧ IsComplexLanglandsParameter (π i) [d i])
    (i j : Fin B.length) (hij : i.val + 1 = j.val) (s : Fin B.length → ℂ)
    (hs : (s i + (d i).exponent).im ≠ (s j + (d j).exponent).im) :
    IsNormalizedHolomorphicAt complexParameterSystem a (Equiv.swap i j) π s := by
  have hB := eq_singletons_of_size_one (fun i => (hπ i).2.1.symm)
  subst B
  choose d' hmem hχ using fun k => exists_complexCharacterData_of_block (π k) (hπ k).1
  have hd : d' = d := funext fun k => List.singleton_inj.mp (List.perm_singleton.mp
    (complexLanglandsParameter_perm (hπ k).1 (complexParameter_singleton_of_character_mem _ _ (hmem k))
      (hπ k).2))
  subst d'
  obtain ⟨U, hU, hUden⟩ := exists_complex_adjacentPresentation_of_weight hij.symm d hχ hmem
    (complexParameterSystem.selfDualMeasure a)
  let z := s i - s j + (d i).exponent - (d j).exponent
  have hz : z.im ≠ 0 := by
    intro he
    apply hs
    simp only [z, Complex.sub_im, Complex.add_im] at he ⊢
    linarith
  refine normalizedHolomorphicAt_of_unnormalized (fun i => (hπ i).2) hU
    (complexPairEpsilon_differentiable a) ?_ ?_
  · rw [MeromorphicFamily.IsRegularAt, hUden]
    change ComplexRankOneMoments.chartRegularizer ((d i).weight - (d j).weight).natAbs z ≠ 0
    unfold ComplexRankOneMoments.chartRegularizer
    exact inv_ne_zero (gamma_ne_zero_of_im_ne_zero (by simpa using hz))
  · rw [normalizingNumerator, permutationInversions_adjacentSwap hij, Finset.prod_singleton]
    change (complexPairLFactor [d i] [(d j).inverse]).denominator (1 + s i - s j) ≠ 0
    rw [complexPairLFactor, show complexPairBlocks [d i] [(d j).inverse] =
      [(d i).mul (d j).inverse] from rfl, complexLFactor_singleton]
    apply inv_ne_zero
    rw [Complex.Gammaℂ]
    apply mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.cpow_ne_zero_iff.mpr (.inl (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))))
    apply gamma_ne_zero_of_im_ne_zero
    intro he
    apply hz
    simp [ComplexCharacterData.mul, ComplexCharacterData.inverse] at he
    simp only [z, Complex.add_im, Complex.sub_im]
    linarith

/-- The off-real inversion regularity holds over both archimedean fields. -/
def DiscreteSeriesOffRealRegularityStatement : Prop :=
  DiscreteSeriesOffRealRegularityFor ℝ realParameterSystem realBlockComplexExponent ∧
    DiscreteSeriesOffRealRegularityFor ℂ complexParameterSystem ComplexCharacterData.exponent

theorem discreteSeriesOffRealRegularity : DiscreteSeriesOffRealRegularityStatement := by
  constructor
  · refine offRealRegularityFor_of_adjacent inducedDeepConeIntegrability.1
      lengthAdditiveDiscreteSeriesCocycle.1 realPairEpsilon_differentiable
      (fun σ d h => (realNormalizingFactors_ne_zero_of_tempered σ (fun i => [d i]) 0
        (fun i p hp => (List.mem_singleton.mp hp) ▸ (h i).1)).1 (by simp)) ?_
    intro a N B π d hπ i j hij s hs
    obtain hstrip | hoff := hs
    · refine realDiscreteInversionHolomorphy a N B π
        (fun l => ⟨(hπ l).1, _, d l, (hπ l).2.1, (hπ l).2.2, rfl⟩) (Equiv.swap i j) s ?_
      intro p hp
      rw [permutationInversions_adjacentSwap hij, Finset.mem_singleton] at hp
      subst p
      exact hstrip
    · exact real_adjacent_regular_of_offReal a N B π d
        (fun l => ⟨(hπ l).1, (hπ l).2.1⟩) i j hij s hoff
  · refine offRealRegularityFor_of_adjacent inducedDeepConeIntegrability.2
      lengthAdditiveDiscreteSeriesCocycle.2 complexPairEpsilon_differentiable
      (fun σ d h => (complexNormalizingFactors_ne_zero_of_tempered σ (fun i => [d i]) 0
        (fun i p hp => (List.mem_singleton.mp hp) ▸ h i)).1 (by simp)) ?_
    intro a N B π d hπ i j hij s hs
    obtain hstrip | hoff := hs
    · exact complexDiscreteSeriesAdjacentHolomorphy a N B π
        (fun l => ⟨(hπ l).1, _, d l, (hπ l).2.1, (hπ l).2.2, rfl⟩) i j hij.symm s hstrip
    · exact complex_adjacent_regular_of_offReal a N B π d
        (fun l => ⟨(hπ l).1, (hπ l).2.1⟩) i j hij s hoff

end Langlands.NormalizedIntertwining.Archimedean
