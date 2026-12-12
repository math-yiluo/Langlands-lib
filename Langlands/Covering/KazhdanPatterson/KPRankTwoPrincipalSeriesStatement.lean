import Langlands.Covering.KazhdanPatterson.KPRankTwoCorresponds
import Langlands.Covering.KazhdanPatterson.KPRankTwoLocalCorrespondenceStatement
import Langlands.Covering.KazhdanPatterson.KPMetaplecticCorrespondenceStatement
import Langlands.Covering.KazhdanPatterson.KPQuasicuspidalSquareIntegrabilityStatement
import Langlands.Covering.KazhdanPatterson.LocalSplitSigmaCompact
import Langlands.JacquetLanglands.PadicSquareIntegrabilityComparison
import Langlands.LocalField.CharZeroPadicRealization

/-! # Reduction of rank-two correspondence to the principal series and discrete series -/

namespace Langlands.KazhdanPatterson

open CategoryTheory MeasureTheory
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

/-- Principal-series inputs in rank two at fixed compatible central characters.
The reverse direction allows the exceptional square of a character nontrivial on `μ_n`. -/
def KPRankTwoPrincipalSeriesStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (hc : (typeASteinbergProjection 2 F).ker ≤ Subgroup.center (TypeASteinbergGroup 2 F))
      (ψ : (typeASteinbergProjection 2 F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let K : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F) :=
      steinbergKPCocycle hc ψ n hn hA H 0
    let G : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F) :=
      K.pointwiseMul (determinantTwist H 0)
    ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (ω : Fˣ →* ℂˣ) (χ : Subgroup.center G.Extension →* ℂˣ),
    (∀ a, χ ⟨inl G a, G.inl_mem_center a⟩ = ε.val a) →
    (∀ z : Fˣ, χ ⟨scalarPowerLift G n z, scalarPowerLift_mem_center G n hA z⟩ = ω z) →
    letI := D.topology
    letI := D.isTopologicalGroup
    let Q := G.Extension ⧸ Subgroup.center G.Extension
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    let Rep := KPGenuineSmoothRep.{0, 0} G D.topology ε
    let Central (L : Rep) := HasScalarCharacter L.obj.representation
      (Subgroup.center G.Extension).subtype χ
    (∀ L : Rep, L.obj.IsIrreducible → IsAdmissible L.obj.representation → Central L →
      ¬ IsKPQuasicuspidal G D hn L.obj.representation →
      ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
        (π : Representation ℂ (GeneralLinear 2 F) W),
        IsKPCharacterLift hn K H 0 D ε L.obj.representation π ∧
        HasScalarCharacter π GeneralLinear.scalar ω ∧ ¬ GeneralLinear.IsSupercuspidal π ∧
        ((∀ (μ : Measure Q) [μ.IsHaarMeasure], L.obj.IsEssentiallySquareIntegrableModuloCenter μ) →
          JacquetLanglands.IsEssentiallySquareIntegrable π)) ∧
    (∀ (W : Type) [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (GeneralLinear 2 F) W),
      HasScalarCharacter π GeneralLinear.scalar ω → ¬ GeneralLinear.IsSupercuspidal π →
      (∃ L : Rep, Central L ∧ IsKPCharacterLift hn K H 0 D ε L.obj.representation π) →
      (∃ L : Rep, ¬ IsKPQuasicuspidal G D hn L.obj.representation ∧ Central L ∧
        IsKPCharacterLift hn K H 0 D ε L.obj.representation π) ∨
        ∃ η : Fˣ →* ℂˣ, (∀ z, ω z = η z ^ 2) ∧ ∃ a : rootsOfUnity n F, η a ≠ 1)

/-- On an odd-order group of roots of unity the square of a character is trivial
only if the character itself is trivial. -/
theorem rankTwo_trivial_of_square {F : Type} [Field F] {n : ℕ} (hodd : Odd n)
    (ω η : Fˣ →* ℂˣ) (he : ∀ a : rootsOfUnity n F, ω a = 1)
    (hs : ∀ z, ω z = η z ^ 2) (a : rootsOfUnity n F) : η a = 1 := by
  obtain ⟨k, hk⟩ := hodd
  have h : η a ^ n = 1 := by rw [← map_pow, a.property, map_one]
  subst n
  rwa [pow_succ, pow_mul, ← hs, he a, one_pow, one_mul] at h

/-- The discrete-series correspondence, star determination and the two principal-series
inputs suffice for all four assertions of the rank-two local correspondence. -/
theorem rankTwoLocalCorrespondence_of_principalSeries
    (hsq : KPQuasicuspidalSquareIntegrabilityStatement.{0,0})
    (hmet : KPMetaplecticCorrespondenceStatement)
    (hstar : KPStarCharacterDeterminationStatement)
    (hps : KPRankTwoPrincipalSeriesStatement) : KPRankTwoLocalCorrespondenceStatement := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH hc ψ hψ K G D ε Rep Corr
  let := D.topology
  let := D.isTopologicalGroup
  have hd := rankTwo_untwisted_diagonal hn hA H hζ hH hc ψ hψ
  have hM := hmet F n hζ hn hA H hH 2 (by decide) 0 hc ψ hψ D ε
  have hP := hps F n hζ hn hA H hH hc ψ hψ D ε
  have hI := rankTwo_injective_of_star hstar F n hζ hn hA H hH hc ψ hψ D ε
  refine ⟨?_, hI, ?_, ?_⟩
  · intro L hi ha
    obtain ⟨χ, hχ⟩ := exists_centralCharacter_of_irreducible_localCover G D L.obj hi
    have hg := rankTwo_genuine_centralCharacter G ε L.obj.representation hi L.property χ hχ
    obtain ⟨ω, _, hr⟩ := rankTwo_centralCharacter_restrict hA H G χ hd
    by_cases hq : IsKPQuasicuspidal G D hn L.obj.representation
    · have hess := hsq F 2 (by decide) n hn G D L.obj hi hq
      obtain ⟨W, hW, mW, π, ⟨_, _, hω⟩, hl, _⟩ := (hM ω χ hg hr).2 L ⟨hi, hess, hχ⟩
      exact ⟨W, hW, mW, π, hl, ω, χ, hχ, hω, hr⟩
    · obtain ⟨W, hW, mW, π, hl, hω, _⟩ := (hP ω χ hg hr).1 L hi ha hχ hq
      exact ⟨W, hW, mW, π, hl, ω, χ, hχ, hω, hr⟩
  · intro W _ _ π ω hi hsc hω he
    obtain ⟨χ, ⟨hg, hr⟩, _⟩ := rankTwo_centralCharacter_existsUnique hn hA H G hd
      (hilbertNormResiduePairing_skew hζ hH) (hilbertNormResiduePairing_radical hζ hH) ε ω he
    have hess : JacquetLanglands.IsEssentiallySquareIntegrable π :=
      JacquetLanglands.padicSupercuspidalEssentialSquareIntegrability
        (CharZeroLocalField.residueChar F) (CharZeroLocalField.padicField F)
        (CharZeroLocalField.topologicalData F) 2 (by decide) W π hi hsc
    obtain ⟨L, hL, hl, _⟩ := (hM ω χ hg hr).1 W π ⟨hi, hess, hω⟩
    refine ⟨L, ?_, hl, ω, χ, hL.2.2, hω, hr⟩
    by_contra hnq
    obtain ⟨ha, _⟩ := hl.2.2.2
    obtain ⟨V, _, _, ρ, hlρ, hωρ, hnsc, hessρ⟩ := (hP ω χ hg hr).1 L hL.1 ha hL.2.2 hnq
    obtain ⟨U, _, _, τ, _, _, hu⟩ := (hM ω χ hg hr).2 L hL
    obtain ⟨e⟩ := hu W π ⟨hi, hess, hω⟩ hl
    obtain ⟨e'⟩ := hu V ρ ⟨hlρ.2.2.1, hessρ hL.2.1, hωρ⟩ hlρ
    exact hnsc (GeneralLinear.isSupercuspidal_of_equiv (e.symm.trans e') hsc)
  · rintro hodd L W _ _ π hq ⟨hl, ω, χ, hχ, hω, hr⟩
    by_contra hnsc
    have hg := rankTwo_genuine_centralCharacter G ε _ hl.1 hl.2.1 χ hχ
    rcases (hP ω χ hg hr).2 W π hω hnsc ⟨L, hχ, hl⟩ with
      ⟨L', hnq, hχ', hl'⟩ | ⟨η, hs, a, ha⟩
    · obtain ⟨e⟩ := hI L L' W W π π ⟨hl, ω, χ, hχ, hω, hr⟩
        ⟨hl', ω, χ, hχ', hω, hr⟩ ⟨Representation.Equiv.refl π⟩
      have eqv := SmoothRep.equivOfIso ((genuineSmoothProperty (inl G) ε).ι.mapIso e)
      exact hnq ((isKPQuasicuspidal_iff_of_equiv G D hn eqv).mp hq)
    · obtain ⟨w, hw, hcomp⟩ := rankTwo_centralCharacter_restrict hA H G χ hd
      exact ha (rankTwo_trivial_of_square hodd ω η
        (fun b => (hr b).symm.trans ((hcomp b).trans (hw b))) hs a)

end Langlands.KazhdanPatterson
