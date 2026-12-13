import Langlands.Covering.KazhdanPatterson.KPRankTwoPrincipalCentre
import Langlands.Covering.KazhdanPatterson.KPRankTwoNonexceptional
import Langlands.Covering.KazhdanPatterson.KPStarCharacterNonvanishing
import Langlands.Covering.KazhdanPatterson.KPCharacterLiftTwist

/-! # The reverse implication for nonexceptional principal series targets -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection inl)
open KTheory Classification

attribute [local instance] trivialCoefficientAction

/-- An ordinary representation equivalent to the induction of a smooth nonexceptional pair. -/
def IsRankTwoPrincipalTarget {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {W : Type} [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear 2 F) W) : Prop :=
  ∃ χ : Fin 2 → Fˣ →* ℂˣ, (∀ i, IsOpen ((χ i).ker : Set Fˣ)) ∧
    IsRankTwoNonexceptional χ ∧ Nonempty (π.Equiv (rankTwoLinearPrincipal χ))

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {W : Type} [AddCommGroup W] [Module ℂ W] {π : Representation ℂ (GeneralLinear 2 F) W}

/-- The parameter product is forced by the scalar character. -/
theorem rankTwoLinearPrincipal_scalar_eq (hi : π.IsIrreducible)
    (ω : Fˣ →* ℂˣ) (hw : HasScalarCharacter π scalar ω)
    (χ : Fin 2 → Fˣ →* ℂˣ) (e : π.Equiv (rankTwoLinearPrincipal χ)) : ω = χ 0 * χ 1 := by
  let : Nontrivial W := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (GeneralLinear 2 F)) π.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  ext z
  have h : e.toLinearEquiv (π (scalar z) v) =
      rankTwoLinearPrincipal χ (scalar z) (e.toLinearEquiv v) :=
    LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' _) v
  rw [hw, map_smul, rankTwoLinearPrincipal_scalar χ] at h
  exact smul_left_injective ℂ (e.toLinearEquiv.map_ne_zero_iff.mpr hv) h

set_option maxHeartbeats 1800000 in
/-- At fixed compatible central characters an ordinary nonexceptional principal series
with a lift has a nonquasicuspidal lift, under the three indicated character results. -/
theorem IsRankTwoPrincipalTarget.exists_nonquasicuspidal_lift [CharZero F]
    (hπ : IsRankTwoPrincipalTarget π)
    (hInd : KPCoverInducedCharacterFormulaStatement.{0,0}) (support : KPGoodRegularSupportStatement)
    (localChar : KPCharacterLocalIntegrabilityStatement)
    {n : ℕ} [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hc : (typeASteinbergProjection 2 F).ker ≤ Subgroup.center (TypeASteinbergGroup 2 F))
    (ψ : (typeASteinbergProjection 2 F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) :
    let K := steinbergKPCocycle hc ψ n hn hA H 0
    let G := K.pointwiseMul (determinantTwist H 0)
    ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (ω : Fˣ →* ℂˣ) (ωt : Subgroup.center G.Extension →* ℂˣ),
    (∀ a, ωt ⟨inl G a, G.inl_mem_center a⟩ = ε.val a) →
    (∀ z : Fˣ, ωt ⟨scalarPowerLift G n z, scalarPowerLift_mem_center G n hA z⟩ = ω z) →
    letI := D.topology
    let Rep := KPGenuineSmoothRep.{0,0} G D.topology ε
    let Central (L : Rep) := HasScalarCharacter L.obj.representation
      (Subgroup.center G.Extension).subtype ωt
    HasScalarCharacter π scalar ω →
    (∃ L : Rep, Central L ∧ IsKPCharacterLift hn K H 0 D ε L.obj.representation π) →
    ∃ L : Rep, ¬ IsKPQuasicuspidal G D hn L.obj.representation ∧ Central L ∧
      IsKPCharacterLift hn K H 0 D ε L.obj.representation π := by
  intro K G D ε ω ωt he hp
  let := D.topology
  intro Rep Central hw
  rintro ⟨L, hL, hl⟩
  obtain ⟨χ, ho, hg, ⟨e⟩⟩ := hπ
  have hs := rankTwoLinearPrincipal_scalar_eq hl.2.2.1 ω hw χ e
  have hG := rankTwo_untwisted_diagonal hn hA H hζ hH hc ψ hψ
  have hK : ∀ t u : Fin 2 → Fˣ, K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u := by
    intro t u
    have h := hG t u
    rw [rankTwo_zero_twist] at h
    exact h
  have ha : IsAdmissible L.obj.representation := hl.2.2.2.choose
  have hne := hasNonzeroKPStarValue_of_support hn hζ support localChar hA H hH
    (by decide : 0 < 2) 0 hc ψ hψ D ε ωt L ha hl.1 hL
  have hl' := hl.congr_right e
  have hχ := IsKPCharacterLift.rankTwo_trivial_on_roots hn hζ K H hH hK D L ha χ ho hl' hne
  obtain ⟨P, hP, hq, hlP⟩ := exists_rankTwo_nonexceptional_lift hn hζ hA H hH hc ψ hψ
    hInd χ ho hχ hg hl'.2.2.1 D ε
  refine ⟨P.principalSeries hn, hq, ?_, hlP.congr_right e.symm⟩
  have heq := P.rankTwoAmbientCharacter_eq hn H hG hA (hilbertNormResiduePairing_skew hζ hH)
    (hilbertNormResiduePairing_radical hζ hH) ωt he (by intro z; rw [hp, hs, hP])
  have hact := P.rankTwoAmbientCharacter_action hn
  rw [heq] at hact
  exact hact

end Langlands.KazhdanPatterson
