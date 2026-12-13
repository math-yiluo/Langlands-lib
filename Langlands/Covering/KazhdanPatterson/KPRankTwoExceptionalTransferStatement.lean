import Langlands.Covering.KazhdanPatterson.KPRankTwoPrincipalSubpair
import Langlands.Representation.Classification.CanonicalConstituents

/-! # Reduction of rank-two principal series transfer to exceptional socles -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar)
open KTheory MeasureTheory
open NormalizedTwoCocycle.Extension (projection)
open Classification (IsIrreducibleSocle)

attribute [local instance] trivialCoefficientAction

/-- For either order of the exceptional parameters the two socles match, with forward
preservation of essential square-integrability. -/
def KPRankTwoExceptionalTransferStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    ∀ (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹),
    ∀ (hc : (typeASteinbergProjection 2 F).ker ≤ Subgroup.center (TypeASteinbergGroup 2 F))
      (ψ : (typeASteinbergProjection 2 F).ker →* rootsOfUnity n F),
    ∀ (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y),
    let K : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F) :=
      steinbergKPCocycle hc ψ n hn hA H 0
    let G : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F) :=
      K.pointwiseMul (determinantTwist H 0)
    ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (P : KPPrincipalSeriesCharacter G D ε) (η : Fˣ →* ℂˣ),
    let χ := P.rankTwoParameter H (rankTwo_untwisted_diagonal hn hA H hζ hH hc ψ hψ) hA
    IsOpen (η.ker : Set Fˣ) → (∀ z : rootsOfUnity n F, η z = 1) → IsRankTwoExceptionalPair χ η →
    letI := D.topology
    letI := D.isTopologicalGroup
    let Q := G.Extension ⧸ Subgroup.center G.Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    ∃ (L : KPGenuineSmoothRep.{0,0} G D.topology ε)
      (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (π : Representation ℂ (GeneralLinear 2 F) W),
      IsIrreducibleSocle (P.principalSeries hn).obj.representation L.obj.representation ∧
      IsIrreducibleSocle (rankTwoLinearPrincipal χ) π ∧
      IsKPCharacterLift hn K H 0 D ε L.obj.representation π ∧
      ((∀ (μ : Measure Q) [μ.IsHaarMeasure], L.obj.IsEssentiallySquareIntegrableModuloCenter μ) →
        JacquetLanglands.IsEssentiallySquareIntegrable π)

private theorem transport_integrability {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace (G ⧸ Subgroup.center G)] [BorelSpace (G ⧸ Subgroup.center G)]
    {V W : SmoothRep.{0,0,0} ℂ G} (ha : V.IsAdmissible) (e : V.representation.Equiv W.representation)
    (μ : Measure (G ⧸ Subgroup.center G)) [μ.IsHaarMeasure]
    (h : V.IsEssentiallySquareIntegrableModuloCenter μ) :
    W.IsEssentiallySquareIntegrableModuloCenter μ := by
  obtain ⟨χ, ho, hs⟩ := (SmoothRep.isEssentiallySquareIntegrableModuloCenter_iff_of_isAdmissible V μ ha).mp h
  exact ⟨χ, ho, (isSquareIntegrableModCenter_of_equiv (twistEquiv χ e) μ hs).2⟩

set_option maxHeartbeats 3200000 in
/-- The nonexceptional dichotomies and the exceptional socle transfer give the principal
series inputs at every pair of compatible central characters. -/
theorem rankTwoPrincipalSeries_of_exceptionalTransfer
    (hmet : KPMetaplecticCorrespondenceStatement) (support : KPGoodRegularSupportStatement)
    (hInd : KPCoverInducedCharacterFormulaStatement.{0,0}) (hlocal : KPCharacterLocalIntegrabilityStatement)
    (hex : KPRankTwoExceptionalTransferStatement) : KPRankTwoPrincipalSeriesStatement := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH hc ψ hψ K G D ε ω ωt he hp
  let := D.topology
  let := D.isTopologicalGroup
  intro Q Rep Central
  let : MeasurableSpace (G.Extension ⧸ Subgroup.center G.Extension) := borel Q
  let : BorelSpace (G.Extension ⧸ Subgroup.center G.Extension) := ⟨rfl⟩
  have hG := rankTwo_untwisted_diagonal hn hA H hζ hH hc ψ hψ
  have hE := hex F n hζ hn hA H hH hc ψ hψ D ε
  constructor
  · intro L hi ha hw hq
    rcases rankTwo_source_dichotomy hn hζ hA H hH hc ψ hψ D ε L hi hq with h | ⟨P, hs, hg⟩
    · obtain ⟨W, _, _, π, hl, hω, hnπ, hns⟩ := exists_nonsupercuspidal_lift_of_rankTwoPrincipalSource
        hn hmet hInd hζ hA H hH hc ψ hψ D ε ω ωt he hp L hi hw h
      exact ⟨W, _, _, π, hl, hω, hnπ, fun hsq => (hns hsq).elim⟩
    obtain ⟨η, ho, hη⟩ := exists_rankTwoExceptionalPair (P.rankTwoParameter_open H hG hn hA) hg
    have hz (z : rootsOfUnity n F) : η z = 1 :=
      (hη.root 0 z).symm.trans (P.rankTwoParameter_root H hG hA 0 z)
    obtain ⟨M, W, _, _, π, hM, hπ, hl, hsq⟩ := hE P η ho hz hη
    obtain ⟨j, hj⟩ := hs
    obtain ⟨e₀⟩ := hM.nonempty_socleEquiv
    let e := (Classification.socleEquivOfInjective (SmoothRep.hom j) hj
      (hM.socle_eq L.obj.representation hi (SmoothRep.hom j) hj)).trans e₀.symm
    obtain ⟨f, hf, _⟩ := hπ.2
    have hpair : IsRankTwoPrincipalSubpair hn H hG hA D P L π := ⟨⟨j, hj⟩, f, hf⟩
    exact ⟨W, _, _, π, hl.of_equiv_left e.symm, hpair.linear_scalar hp hi hw,
      rankTwo_not_supercuspidal_of_embedding hπ.1 f hf,
      fun h => hsq fun μ _ => transport_integrability (V := L.obj) (W := M.obj) ha e μ (h μ)⟩
  · intro W _ _ π hw hq h
    have hl := h.choose_spec.2
    have hi := hl.2.2.1
    have ha : IsAdmissible π := hl.2.2.2.choose_spec.choose
    rcases rankTwo_target_dichotomy hi ha hq with hπ | hπ
    · exact Or.inl (hπ.exists_nonquasicuspidal_lift hInd support
        hlocal hζ hn hA H hH hc ψ hψ D ε ω ωt he hp hw h)
    rcases hπ.parameters (n := n) hi hw with ⟨χ, η, ho, hη, hg, _, hz, f, hf⟩ | hexc
    · have hskew := hilbertNormResiduePairing_skew hζ hH
      have hrad := hilbertNormResiduePairing_radical hζ hH
      obtain ⟨P, rfl⟩ := exists_rankTwoParameter H hG hA hskew hrad ε χ hz D hn ho
      obtain ⟨M, U, _, _, ρ, hM, hρ, hlM, _⟩ := hE P η hη
        (fun z => (hg.root 0 z).symm.trans (hz 0 z)) hg
      obtain ⟨e₀⟩ := hρ.nonempty_socleEquiv
      let e := (Classification.socleEquivOfInjective f hf (hρ.socle_eq π hi f hf)).trans e₀.symm
      obtain ⟨j, hj, _⟩ := hM.2
      have hpair : IsRankTwoPrincipalSubpair hn H hG hA D P M π :=
        ⟨⟨SmoothRep.ofHom j, hj⟩, f, hf⟩
      exact Or.inl ⟨M, KPPrincipalSeriesCharacter.rankTwo_sub_not_quasicuspidal hM.1 hpair.1,
        hpair.genuine_scalar hp hskew hrad he hi hw, hlM.of_equiv_right e.symm⟩
    · exact Or.inr hexc

end Langlands.KazhdanPatterson
