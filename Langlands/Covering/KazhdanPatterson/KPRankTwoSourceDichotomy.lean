import Langlands.Covering.KazhdanPatterson.KPTorusModel
import Langlands.Covering.KazhdanPatterson.KPRankTwoLinearIrreducibility
import Langlands.Covering.KazhdanPatterson.KPRankTwoPrincipalSource

/-! # Reduction of the genuine rank-two principal series to exceptional ratios -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open KTheory

attribute [local instance] trivialCoefficientAction

/-- The representation embeds in a principal series with exceptional parameter ratio. -/
def IsRankTwoExceptionalSource {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) {σ : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F)}
    (hσ : ∀ t u : Fin 2 → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (D : LocalSplitData (projection σ))
    {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
    (L : KPGenuineSmoothRep.{0,0} σ D.topology ε) : Prop :=
  letI := D.topology
  ∃ P : KPPrincipalSeriesCharacter σ D ε,
    SmoothRep.IsSubrepresentation L.obj (P.principalSeries hn).obj ∧
    ¬ IsRankTwoNonexceptional (P.rankTwoParameter H hσ hA)

set_option maxHeartbeats 1600000 in
/-- A nonquasicuspidal irreducible is a full principal series with irreducible ordinary
transfer or embeds in a principal series with exceptional ratio. -/
theorem rankTwo_source_dichotomy {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {n : ℕ} [NeZero n] (hn : (n : F) ≠ 0)
    (hζ : (primitiveRoots n F).Nonempty) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hc : (typeASteinbergProjection 2 F).ker ≤ Subgroup.center (TypeASteinbergGroup 2 F))
    (ψ : (typeASteinbergProjection 2 F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) :
    let K := steinbergKPCocycle hc ψ n hn hA H 0
    let G := K.pointwiseMul (determinantTwist H 0)
    ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    letI := D.topology
    ∀ L : KPGenuineSmoothRep.{0,0} G D.topology ε, L.obj.IsIrreducible →
    ¬ IsKPQuasicuspidal G D hn L.obj.representation →
    IsRankTwoPrincipalSource hn H (rankTwo_untwisted_diagonal hn hA H hζ hH hc ψ hψ) hA D L ∨
    IsRankTwoExceptionalSource hn H (rankTwo_untwisted_diagonal hn hA H hζ hH hc ψ hψ) hA D L := by
  intro K G D ε
  let := D.topology
  intro L hi hq
  obtain ⟨P, hsub⟩ := exists_rankTwo_principal_embedding hn G D L hi hq
  have hG := rankTwo_untwisted_diagonal hn hA H hζ hH hc ψ hψ
  by_cases hg : IsRankTwoNonexceptional (P.rankTwoParameter H hG hA)
  · have : L.obj.representation.IsIrreducible := hi
    have : (P.principalSeries hn).obj.representation.IsIrreducible :=
      P.rankTwo_irreducible hn hζ hA H hH hc ψ hψ (rankTwo_zero_twist H K) hG hg
    obtain ⟨f, hf⟩ := hsub
    refine Or.inl ⟨P, ⟨(SmoothRep.hom f).ofBijective ?_⟩,
      rankTwoLinearPrincipal_irreducible _ (P.rankTwoParameter_open H hG hn hA) hg⟩
    apply (Representation.IsIrreducible.bijective_or_eq_zero (SmoothRep.hom f)).resolve_right
    intro he
    have : Nontrivial L.obj := CuspidalSupport.nontrivial_of_isIrreducible L.obj.representation
    obtain ⟨v, hv⟩ := exists_ne (0 : L.obj)
    exact hv (hf (by rw [he]; rfl))
  · exact Or.inr ⟨P, hsub, hg⟩

end Langlands.KazhdanPatterson
