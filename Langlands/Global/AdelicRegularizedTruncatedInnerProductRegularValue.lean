import Langlands.Global.AdelicTwistedPairingQTerm
import Langlands.Global.AdelicRelativeTruncationRapidDecayStatement

/-! # Values of a regularized pairing at prescribed regular parameters -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false

namespace Langlands.Global.ArthurTruncation

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions ArthurParabolicSpaces
  Langlands.Analysis.ConeIntegral Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  (D : RelativeRootReflectionData i) (hρ : Function.Bijective (restrictToTorus F i ν ∅))
  {K : Subgroup (AdelicGroupPoints F G)} (hKmax : IsMaximalCompactSubgroup F G K)
  (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hKstd : ∀ S : StandardIndex hG hi ν, IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K)
  (hKpos : ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
    AdelicSiegelFactors.IsSiegelAlgebraicSetup F G T i ν T₀ j →
      AdelicSiegelFactors.IsPositiveTorusCompatible F G T i ν T₀ j K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hrho : IsClosedSubgroup rho) (μ₁ : Measure (normOneSubgroup F G)) [μ₁.IsHaarMeasure]

local notation "Roots" => characterLattice T
local notation "Δf" => simpleFinset ν hG hi
local notation "Points" => AdelicGroupPoints F G
local notation "Idx" => Langlands.Global.StandardIndex F G i ν
local notation "𝓕" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
set_option quotPrecheck false in
local notation "Kinf" => K.comap (ofInfinite F G).toMonoidHom
set_option quotPrecheck false in
local notation "Q[" S "]" => (𝓕).finsetIndex S

include hKmax hKstd hKpos hrho in
/-- **Lapid 2011, Lemma 5 (2), regularity in the twist.** For `T` beyond a common threshold, the
meromorphic continuation of `I_Q` has a value at any twist regular for each of its `R`-terms.
The regularity sets `qRegularSet` are specified by the constant-term labels and the cone edges. -/
theorem exists_regularizedTruncatedInnerProduct_of_qRegularSet
    (h11 : RelativeTruncatedInnerProductPolyExpStatement)
    (hRRD : RelativeTruncationRapidDecayStatement) :
    ∃ c₀ : ℝ, ∀ {SQ : Finset Roots} (hSQ : SQ ⊆ Δf) {φ ψ : Points → ℂ},
      (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SQ] φ →
      (𝓕).IsAutomorphicOn hsmooth Kinf rho Q[SQ] ψ →
    ∀ (k k' : Idx → ℕ)
      (lam : ∀ S : Idx, Fin (k S) → ComplexCharacterParameter F ((𝓕).P S))
      (lam' : ∀ S : Idx, Fin (k' S) → ComplexCharacterParameter F ((𝓕).P S))
      (f : ∀ S : Idx, Fin (k S) → Points → ℂ) (f' : ∀ S : Idx, Fin (k' S) → Points → ℂ)
      (n : ℕ),
      (∀ S, S ≤ Q[SQ] → ∀ j, (𝓕).HasPolynomialOrbit S (lam S j) n (f S j)) →
      (∀ S, S ≤ Q[SQ] → ∀ j, (𝓕).HasPolynomialOrbit S (lam' S j) n (f' S j)) →
      (∀ S, S ≤ Q[SQ] → (𝓕).constantTerm S φ = ∑ j, f S j) →
      (∀ S, S ≤ Q[SQ] → (𝓕).constantTerm S ψ = ∑ j, f' S j) →
    ∀ (ω₀ : V T →ₗ[ℝ] ℂ),
      (∀ SR : ↥SQ.powerset, ω₀ ∈ qRegularSet hG hi hν D SR.1
        ((Finset.mem_powerset.mp SR.2).trans hSQ) SQ k k' lam lam') →
    ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c₀ < eval T α Tp) →
      ∃ u, HasRegularizedTruncatedInnerProduct hG hi D hK₀ hρ μ₁ SQ Tp φ ψ ω₀ u := by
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
  refine ⟨max c₁ c₂, ?_⟩
  intro SQ hSQ φ ψ hφ hψ k k' lam lam' f f' n hf hf' hct hct' ω₀ hω₀ Tp hTp
  have : Finite Idx := (𝓕).finite_standardIndex
  let : Fintype Idx := Fintype.ofFinite _
  let b := max (Finset.univ.sup k) (Finset.univ.sup k')
  have hk : ∀ S, k S ≤ b := fun S =>
    (Finset.le_sup (f := k) (Finset.mem_univ S)).trans (le_max_left _ _)
  have hk' : ∀ S, k' S ≤ b := fun S =>
    (Finset.le_sup (f := k') (Finset.mem_univ S)).trans (le_max_right _ _)
  obtain ⟨l₁, hl₁⟩ := H11 b n
  let U (SR : ↥SQ.powerset) := qRegularSet hG hi hν D SR.1
    ((Finset.mem_powerset.mp SR.2).trans hSQ) SQ k k' lam lam'
  have hR (SR : ↥SQ.powerset) : ∃ (M : (V T →ₗ[ℝ] ℂ) → ℂ) (C : ℝ),
      IsMeromorphicInCoordinatesOn M (U SR) ∧ 0 ≤ C ∧
      ∀ ω ∈ negativeCorootParameters ν D C,
        Integrable (fun q : LeftCosetSpace (parabolicNormOneSubgroup i ν (SR.1 : Set Roots)) =>
          twistedPairingIntegrand hG hi D hK₀ hρ SR.1 SQ Tp ω φ ψ
            ((q.out : normOneSubgroup F G) : Points))
          (parabolicNormOneQuotientMeasure i ν (SR.1 : Set Roots) μ₁) ∧
        ∫ q : LeftCosetSpace (parabolicNormOneSubgroup i ν (SR.1 : Set Roots)),
          twistedPairingIntegrand hG hi D hK₀ hρ SR.1 SQ Tp ω φ ψ
            ((q.out : normOneSubgroup F G) : Points)
          ∂(parabolicNormOneQuotientMeasure i ν (SR.1 : Set Roots) μ₁) = M ω := by
    have hRQ : SR.1 ⊆ SQ := Finset.mem_powerset.mp SR.2
    have hSR : SR.1 ⊆ Δf := hRQ.trans hSQ
    obtain ⟨ρ, inst, node, Qc, Rc, hdata⟩ := exists_isTranslatedConeData
      (ArthurRelative.mixed_bijective hG hi D hν hSR (coe_simpleFinset_subset hG hi))
      (volume : Measure ((Δf \ SR.1 : Finset Roots) → ℝ))
      (ArthurRelative.coneRootSet SR.1 Δf SQ) (n + n)
    obtain ⟨M, hM, hconv, -⟩ := exists_qTerm_of_automorphicOn hG hi hν D hK₀ hρ SR.1 rho
      hsmooth Kinf hSR hRQ hSQ hrho μ₁ (HD SR.1 hSR) (hl₁ SR.1 hSR) hdata k k' hk hk'
      lam lam' hφ hψ f f' hf hf' hct hct'
    obtain ⟨C, hC0, hC⟩ := hconv Tp hTp
    exact ⟨fun ω => M ω Tp, C, hM Tp, hC0, hC⟩
  choose M C hmero hC0 hC using hR
  have : Module.Finite ℝ (V T) := hi.isSplitSubtorus.1.finite_realCocharacterSpace
  have : FiniteDimensional ℂ (V T →ₗ[ℝ] ℂ) := Module.Finite.of_restrictScalars_finite ℝ ℂ _
  have hUtot : IsOpenDenseInCoordinates (⋂ SR : ↥SQ.powerset, U SR) :=
    IsOpenDenseInCoordinates.iInter fun SR => isOpenDenseInCoordinates_qRegularSet hG hi hν D SR.1
      ((Finset.mem_powerset.mp SR.2).trans hSQ) SQ k k' lam lam'
  refine ⟨∑ SR, M SR ω₀, fun ω => ∑ SR, M SR ω, ⋂ SR, U SR,
    negativeCorootParameters ν D (∑ SR, C SR), ?_, Set.mem_iInter.mpr hω₀, rfl,
    fun N e => isOpen_preimage_negativeCorootParameters hG hi D _ e,
    negativeCorootParameters_nonempty hG hi hν D _, fun ω hω => ?_⟩
  · exact isMeromorphicInCoordinatesOn_sum' _ hUtot fun SR _ =>
      (hmero SR).mono' hUtot (Set.iInter_subset _ SR)
  · have hmem (SR : ↥SQ.powerset) : ω ∈ negativeCorootParameters ν D (C SR) :=
      fun α => (hω α).trans_le (neg_le_neg
        (Finset.single_le_sum (f := C) (fun SR _ => hC0 SR) (Finset.mem_univ SR)))
    refine ⟨fun SR hSR => (hC ⟨SR, hSR⟩ ω (hmem _)).1, ?_⟩
    unfold twistedTruncatedInnerProduct
    exact (Finset.sum_congr rfl fun SR _ => ((hC SR ω (hmem SR)).2).symm).trans
      (Finset.sum_coe_sort SQ.powerset (fun SR : Finset Roots =>
        ∫ q : LeftCosetSpace (parabolicNormOneSubgroup i ν (SR : Set Roots)),
          twistedPairingIntegrand hG hi D hK₀ hρ SR SQ Tp ω φ ψ
            ((q.out : normOneSubgroup F G) : Points)
          ∂(parabolicNormOneQuotientMeasure i ν (SR : Set Roots) μ₁)))

end Langlands.Global.ArthurTruncation
