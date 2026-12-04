import Langlands.Global.AdelicTwistedPairingQTerm
import Langlands.Global.AdelicRegularizedTruncatedInnerProductPolyExpStatement
import Langlands.Global.AdelicRegularizedTruncatedInnerProductBasic
import Langlands.Global.AdelicRelativeTruncatedInnerProductPolyExpStatement
import Langlands.Global.AdelicRelativeTruncationRapidDecayStatement

/-! # Lapid's regularized integrals are polynomial exponential in `T`: reduction

`RegularizedTruncatedInnerProductPolyExpStatement` (Lapid 2011, Lemma 5 (2)) follows from Lapid's
formula (11) for the Levi subgroups (`RelativeTruncatedInnerProductPolyExpStatement`) and the rapid
decay of relatively truncated forms (`RelativeTruncationRapidDecayStatement`). -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal NNReal Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions ArthurParabolicSpaces PositiveRealTorus
  ArthurTruncation Langlands.Analysis.ConeIntegral Langlands.Analysis.Meromorphic

/-- **Lapid 2011, Lemma 5 (2), from formula (11) for the Levi subgroups and the rapid decay of
relative truncations.** For each standard `Q ⊆ P` the `Q`-term of `I_P(φ, ψ, τ̂_P, T, ω)` has the
closed form of `ArthurTruncation.exists_qTerm_of_automorphicOn`; the sum of these closed forms is
a meromorphic continuation of `I_P` in `ω`, regular off the hyperplanes
`ArthurTruncation.qHyperplanes`, and polynomial exponential in `T`. -/
theorem regularizedTruncatedInnerProductPolyExp_of_relative
    (h11 : RelativeTruncatedInnerProductPolyExpStatement)
    (hRRD : RelativeTruncationRapidDecayStatement) :
    RegularizedTruncatedInnerProductPolyExpStatement := by
  intro F _ _ G _ _ T i _ ν hG hi hν fam D hρ K hKmax hK₀ hKstd hKpos N d rho hsmooth hrho μ₁ hμ₁
    Kinf
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : μ₁.IsHaarMeasure := hμ₁
  obtain ⟨c₂, hc₂⟩ := relativeTruncation_positiveTorusMap_mul_decay_of_rapidDecay hRRD hG hi hν D
    hρ hKmax hK₀ hKstd hKpos rho hsmooth hrho
  obtain ⟨c₁, hc₁⟩ := h11 F G T i ν hG hi hν D hρ K hKmax hK₀ hKstd hKpos rho hsmooth hrho
  have HD : ∀ SQ : Finset (characterLattice T), SQ ⊆ simpleFinset ν hG hi →
      RelativeDecayAt hG hi hν D hK₀ hρ SQ rho hsmooth Kinf (max c₁ c₂) :=
    fun SQ hSQ φ' hφ' Tp hTp => hc₂ SQ hSQ φ' hφ' Tp
      fun α hα => lt_of_le_of_lt (le_max_right _ _) (hTp α hα)
  have H11 : ∀ b n : ℕ, ∃ l₁ : ℕ, ∀ SQ : Finset (characterLattice T),
      SQ ⊆ simpleFinset ν hG hi →
      LeviElevenAt hG hi hν D hK₀ hρ SQ rho hsmooth Kinf (max c₁ c₂) b n l₁ := by
    intro b n
    obtain ⟨l₁, hl₁⟩ := hc₁ b n
    refine ⟨l₁, fun SQ hSQ φ ψ hφ hψ k k' hk hk' lam lam' f f' hf hf' hct hct' g => ?_⟩
    obtain ⟨P, hP, hPe⟩ := hl₁ SQ hSQ Measure.haar inferInstance φ ψ hφ hψ k k' hk hk' lam lam' f
      f' hf hf' hct hct' g
    exact ⟨P, hP, fun Tp hTp => hPe Tp fun α hα => lt_of_le_of_lt (le_max_left _ _) (hTp α hα)⟩
  clear hc₁ hc₂ h11 hRRD
  refine ⟨max c₁ c₂, fun SP k k' lam lam' => SP.powerset.biUnion fun SQ =>
    if hSQ : SQ ⊆ simpleFinset ν hG hi then qHyperplanes hG hi hν D SQ hSQ SP k k' lam lam'
    else ∅, ?_, ?_⟩
  · intro SP k k' lam lam' h hh
    obtain ⟨SQ, -, hSQh⟩ := Finset.mem_biUnion.mp hh
    by_cases hSQ : SQ ⊆ simpleFinset ν hG hi
    · simp only [hSQ, ↓reduceDIte] at hSQh
      exact qHyperplanes_fst_ne_zero hG hi hν D SQ hSQ SP k k' lam lam' hSQh
    · simp only [hSQ, ↓reduceDIte, Finset.notMem_empty] at hSQh
  · intro b n
    obtain ⟨l₁, hl₁⟩ := H11 b n
    clear H11
    have hdataEx : ∀ SQ SP : Finset (characterLattice T), ∃ lq : ℕ,
        ∀ hSQ : SQ ⊆ simpleFinset ν hG hi, ∃ (ρ : Type) (_ : Fintype ρ)
          (node : ρ → (simpleFinset ν hG hi \ SQ : Finset (characterLattice T)) → ℝ)
          (Qc : ρ → ((simpleFinset ν hG hi \ SQ : Finset (characterLattice T)) → ℝ) → ℂ)
          (Rc : ρ → MvPolynomial (simpleFinset ν hG hi \ SQ : Finset (characterLattice T)) ℂ),
          IsTranslatedConeData
            (ArthurRelative.mixed_bijective hG hi D hν hSQ (coe_simpleFinset_subset hG hi))
            (volume : Measure ((simpleFinset ν hG hi \ SQ : Finset (characterLattice T)) → ℝ))
            (ArthurRelative.coneRootSet SQ (simpleFinset ν hG hi) SP) (n + n) node Qc Rc ∧
          b * (b * ((Finset.univ : Finset ρ).card *
            ((Nat.card (StandardIndex F G i ν) * (b * b) * (l₁ + 1)) * (n + n + 1)))) ≤ lq := by
      intro SQ SP
      by_cases hSQ : SQ ⊆ simpleFinset ν hG hi
      · obtain ⟨ρ, inst, node, Qc, Rc, hdata⟩ := exists_isTranslatedConeData
          (ArthurRelative.mixed_bijective hG hi D hν hSQ (coe_simpleFinset_subset hG hi))
          (volume : Measure ((simpleFinset ν hG hi \ SQ : Finset (characterLattice T)) → ℝ))
          (ArthurRelative.coneRootSet SQ (simpleFinset ν hG hi) SP) (n + n)
        exact ⟨_, fun _ => ⟨ρ, inst, node, Qc, Rc, hdata, le_rfl⟩⟩
      · exact ⟨0, fun h => absurd h hSQ⟩
    choose lq hlq using hdataEx
    refine ⟨∑ SP' ∈ (simpleFinset ν hG hi).powerset,
      SP'.powerset.card * ∑ SQ' ∈ (simpleFinset ν hG hi).powerset, lq SQ' SP', ?_⟩
    intro SP hSP k k' hk hk' lam lam' φ ψ hφ hψ f f' hf hf' hct hct' ω₀ hω₀ A
    -- the closed form of each `Q`-term
    have hQ : ∀ SQ : ↥SP.powerset, ∃ M : (V T →ₗ[ℝ] ℂ) → V T → ℂ, ∃ U : Set (V T →ₗ[ℝ] ℂ),
        IsOpenDenseInCoordinates U ∧ ω₀ ∈ U ∧
        (∀ Tp : V T, IsMeromorphicInCoordinatesOn (fun ω => M ω Tp) U) ∧
        (∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, max c₁ c₂ < eval T α Tp) →
          ∃ C : ℝ, 0 ≤ C ∧ ∀ ω ∈ negativeCorootParameters ν D C,
            Integrable (fun q : LeftCosetSpace (parabolicNormOneSubgroup i ν
                ((SQ.1 : Finset (characterLattice T)) : Set (characterLattice T))) =>
                twistedPairingIntegrand hG hi D hK₀ hρ SQ.1 SP Tp ω φ ψ
                  ((q.out : normOneSubgroup F G) : AdelicGroupPoints F G))
              (parabolicNormOneQuotientMeasure i ν
                ((SQ.1 : Finset (characterLattice T)) : Set (characterLattice T)) μ₁) ∧
            ∫ q : LeftCosetSpace (parabolicNormOneSubgroup i ν
                ((SQ.1 : Finset (characterLattice T)) : Set (characterLattice T))),
                twistedPairingIntegrand hG hi D hK₀ hρ SQ.1 SP Tp ω φ ψ
                  ((q.out : normOneSubgroup F G) : AdelicGroupPoints F G)
                ∂(parabolicNormOneQuotientMeasure i ν
                  ((SQ.1 : Finset (characterLattice T)) : Set (characterLattice T)) μ₁) =
              M ω Tp) ∧
        ∃ p : V T → ℂ, Langlands.Analysis.IsPolyExpWithin A
            (∑ SQ' ∈ (simpleFinset ν hG hi).powerset, lq SQ' SP) p ∧
          ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, max c₁ c₂ < eval T α Tp) →
            M ω₀ Tp = p Tp := by
      intro SQ
      have hQP : SQ.1 ⊆ SP := Finset.mem_powerset.mp SQ.2
      have hSQ : SQ.1 ⊆ simpleFinset ν hG hi := hQP.trans hSP
      obtain ⟨ρ, inst, node, Qc, Rc, hdata, hle⟩ := hlq SQ.1 SP hSQ
      obtain ⟨M, hM1, hM2, hM3⟩ := exists_qTerm_of_automorphicOn hG hi hν D hK₀ hρ SQ.1 rho
        hsmooth Kinf hSQ hQP hSP hrho μ₁ (HD SQ.1 hSQ) (hl₁ SQ.1 hSQ) hdata k k' hk hk' lam lam'
        hφ hψ f f' hf hf' hct hct'
      refine ⟨M, qRegularSet hG hi hν D SQ.1 hSQ SP k k' lam lam',
        isOpenDenseInCoordinates_qRegularSet hG hi hν D SQ.1 hSQ SP k k' lam lam',
        mem_qRegularSet_of_forall_ne hG hi hν D SQ.1 hSQ SP k k' lam lam' (fun h hh =>
          hω₀ h (Finset.mem_biUnion.mpr ⟨SQ.1, SQ.2, by
            simp only [hSQ, ↓reduceDIte]
            exact hh⟩)), hM1, hM2, ?_⟩
      obtain ⟨p, hp, hpe⟩ := hM3 ω₀
      refine ⟨p, (hp.mono_exponents ?_).mono_bound (hle.trans
        (Finset.single_le_sum (f := fun SQ' => lq SQ' SP) (fun _ _ => Nat.zero_le _)
          (Finset.mem_powerset.mpr hSQ))), hpe⟩
      rintro ℓ ⟨S, hS, j, j', rfl⟩
      exact ⟨SQ.1, hQP, S, hS, j, j', rfl⟩
    choose M U hU hωU hmero hconv p hp hpe using hQ
    clear hlq hl₁ HD hf hf' hct hct' hω₀
    have : Module.Finite ℝ (V T) := hi.isSplitSubtorus.1.finite_realCocharacterSpace
    have : FiniteDimensional ℂ (V T →ₗ[ℝ] ℂ) := Module.Finite.of_restrictScalars_finite ℝ ℂ _
    have hUtot : IsOpenDenseInCoordinates (⋂ SQ : ↥SP.powerset, U SQ) :=
      IsOpenDenseInCoordinates.iInter hU
    have hreg : ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, max c₁ c₂ < eval T α Tp) →
        HasRegularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SP Tp φ ψ ω₀
          (∑ SQ : ↥SP.powerset, M SQ ω₀ Tp) := by
      intro Tp hTp
      choose C hC0 hC using fun SQ : ↥SP.powerset => hconv SQ Tp hTp
      refine ⟨fun ω => ∑ SQ : ↥SP.powerset, M SQ ω Tp, ⋂ SQ : ↥SP.powerset, U SQ,
        negativeCorootParameters ν D (∑ SQ : ↥SP.powerset, C SQ), ?_, Set.mem_iInter.mpr hωU, rfl,
        fun n e => isOpen_preimage_negativeCorootParameters hG hi D _ e,
        negativeCorootParameters_nonempty hG hi hν D _, fun ω hω => ?_⟩
      · exact isMeromorphicInCoordinatesOn_sum' _ hUtot fun SQ _ =>
          (hmero SQ Tp).mono' hUtot (Set.iInter_subset _ SQ)
      · have hmem : ∀ SQ : ↥SP.powerset, ω ∈ negativeCorootParameters ν D (C SQ) :=
          fun SQ α => (hω α).trans_le (neg_le_neg
            (Finset.single_le_sum (f := C) (fun SQ _ => hC0 SQ) (Finset.mem_univ SQ)))
        refine ⟨fun SQ hSQ => (hC ⟨SQ, hSQ⟩ ω (hmem _)).1, ?_⟩
        change ∑ SQ : ↥SP.powerset, M SQ ω Tp =
          twistedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SP Tp φ ψ ω
        unfold twistedTruncatedInnerProduct
        exact (Finset.sum_congr rfl fun SQ _ => ((hC SQ ω (hmem SQ)).2).symm).trans
          (Finset.sum_coe_sort SP.powerset (fun SQ : Finset (characterLattice T) =>
            ∫ q : LeftCosetSpace (parabolicNormOneSubgroup i ν (SQ : Set (characterLattice T))),
              twistedPairingIntegrand hG hi D hK₀ hρ SQ SP Tp ω φ ψ
                ((q.out : normOneSubgroup F G) : AdelicGroupPoints F G)
              ∂(parabolicNormOneQuotientMeasure i ν (SQ : Set (characterLattice T)) μ₁)))
    refine ⟨fun Tp hTp => ⟨_, hreg Tp hTp⟩, fun Tp => ∑ SQ : ↥SP.powerset, p SQ Tp, ?_,
      fun Tp hTp => ?_⟩
    · have h1 := Langlands.Analysis.IsPolyExpWithin.finset_sum (Finset.univ : Finset ↥SP.powerset)
        (f := fun SQ Tp => p SQ Tp) fun SQ _ => hp SQ
      refine h1.mono_bound ?_
      rw [Finset.card_univ, Fintype.card_coe]
      exact Finset.single_le_sum (f := fun SP' : Finset (characterLattice T) =>
        SP'.powerset.card * ∑ SQ' ∈ (simpleFinset ν hG hi).powerset, lq SQ' SP')
        (fun _ _ => Nat.zero_le _) (Finset.mem_powerset.mpr hSP)
    · rw [regularizedTruncatedInnerProduct_eq hG hi hν D hK₀ hρ μ₁ hSP Tp φ ψ (hreg Tp hTp)]
      exact Finset.sum_congr rfl fun SQ _ => hpe SQ Tp hTp

end Langlands.Global
