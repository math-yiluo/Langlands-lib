import Langlands.Covering.KazhdanPatterson.KPRankTwoCentralCharacters
import Langlands.Covering.KazhdanPatterson.KPRankTwoParameterExistence
import Langlands.Covering.KazhdanPatterson.KPRankTwoPrincipalTransfer
import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesIrreducibilityProof
import Langlands.Covering.KazhdanPatterson.KPQuasicuspidalMaximalJacquet
import Langlands.Representation.CuspidalSupport.JacquetVanishingSubgroups

/-! # The nonexceptional range of rank-two principal series -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open _root_.CategoryTheory KTheory

attribute [local instance] trivialCoefficientAction

/-- The single positive-root ratio avoids both reducibility values. -/
def IsRankTwoNonexceptional {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (χ : Fin 2 → Fˣ →* ℂˣ) : Prop :=
  χ 0 / χ 1 ≠ kpAbsoluteValueCharacter F ∧ χ 0 / χ 1 ≠ (kpAbsoluteValueCharacter F)⁻¹

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} (hn : (n : F) ≠ 0)
  {σ : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (P : KPPrincipalSeriesCharacter σ D ε)

/-- Every irreducible quotient of a rank-two principal series has nonzero Borel Jacquet module. -/
theorem KPPrincipalSeriesCharacter.rankTwo_quotient_not_quasicuspidal
    (Y : KPGenuineSmoothRep.{0,0} σ D.topology ε) (f : P.principalSeries hn ⟶ Y)
    (hf : letI := D.topology; Function.Surjective (SmoothRep.hom f.hom))
    (hi : letI := D.topology; Y.obj.IsIrreducible) :
    letI := D.topology
    ¬ IsKPQuasicuspidal σ D hn Y.obj.representation := by
  let := D.topology
  intro h
  have hp : (singletons 2).parabolic F ≠ ⊤ := by
    intro he
    have hs : Subsingleton (Fin 2) :=
      CuspidalSupport.block_indices_subsingleton_of_parabolic_eq_top _ he
    exact not_subsingleton (Fin 2) hs
  let X := Y.obj
  have : Nontrivial X.representation.asModule :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ σ.Extension) X.representation.asModule
  apply not_subsingleton X.representation.asModule
  exact kpPrincipalSeriesQuotientJacquet F 2 n σ D hn ε P.subgroup P.maximal P.character
    P.continuous_character P.coefficient Y f hf
    (subsingleton_kpNormalizedJacquet_of_isKPQuasicuspidal σ D hn ε Y h _ hp)

variable [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (hc : (typeASteinbergProjection 2 F).ker ≤ Subgroup.center (TypeASteinbergGroup 2 F))
  (ψ : (typeASteinbergProjection 2 F).ker →* rootsOfUnity n F)
  (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y)

include hψ hH in
/-- In rank two the criterion of Kazhdan–Patterson reduces to the parameter ratio. -/
theorem KPPrincipalSeriesCharacter.rankTwo_irreducible
    (he : σ = steinbergKPCocycle hc ψ n hn hA H 0)
    (hσ : ∀ t u : Fin 2 → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)
    (hg : IsRankTwoNonexceptional (P.rankTwoParameter H hσ hA)) :
    letI := D.topology
    (P.principalSeries hn).obj.IsIrreducible := by
  subst σ
  apply kpPrincipalSeriesIrreducibility F 2 n hζ hn H hH 0 hc ψ hψ (by decide) D ε
    P.subgroup P.maximal P.character P.continuous_character P.coefficient
  intro i j hij
  have hi : i = 0 := by omega
  have hj : j = 1 := by omega
  subst i j
  have hr : kpRootPowerCharacter _ H 0 n hA hσ P.centralCharacter 0 1 =
      P.rankTwoParameter H hσ hA 0 / P.rankTwoParameter H hσ hA 1 :=
    MonoidHom.ext fun x => kpRootPowerCharacter_apply_eq_div _ H 0 n hA hσ P.centralCharacter 0 1 x
  exact hr.symm ▸ hg

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [NeZero n] in
theorem rankTwo_zero_twist (K : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F)) :
    K.pointwiseMul (determinantTwist H 0) = K := by
  have he (a b : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F))
      (h : a.toFun = b.toFun) : a = b := by
    cases a
    cases b
    cases h
    rfl
  apply he
  funext ⟨x, y⟩
  rw [CentralTwoCocycle.pointwiseMul_apply, determinantTwist_apply, zpow_zero, mul_one]

set_option maxHeartbeats 1600000 in
include hH hψ in
/-- Assuming the cover induction formula, a smooth nonexceptional pair trivial on
roots of unity with irreducible ordinary induction has a nonquasicuspidal lift. -/
theorem exists_rankTwo_nonexceptional_lift (hInd : KPCoverInducedCharacterFormulaStatement.{0,0})
    (χ : Fin 2 → Fˣ →* ℂˣ) (ho : ∀ i, IsOpen ((χ i).ker : Set Fˣ))
    (hχ : ∀ i (a : rootsOfUnity n F), χ i a.val = 1)
    (hg : IsRankTwoNonexceptional χ) (hi : (rankTwoLinearPrincipal χ).IsIrreducible) :
    let K := steinbergKPCocycle hc ψ n hn hA H 0
    let G := K.pointwiseMul (determinantTwist H 0)
    ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    letI := D.topology
    ∃ P : KPPrincipalSeriesCharacter G D ε,
      P.rankTwoParameter H (rankTwo_untwisted_diagonal hn hA H hζ hH hc ψ hψ) hA = χ ∧
      ¬ IsKPQuasicuspidal G D hn (P.principalSeries hn).obj.representation ∧
      IsKPCharacterLift hn K H 0 D ε (P.principalSeries hn).obj.representation
        (rankTwoLinearPrincipal χ) := by
  intro K G D ε
  let := D.topology
  have hG := rankTwo_untwisted_diagonal hn hA H hζ hH hc ψ hψ
  have he : G = K := rankTwo_zero_twist H K
  have hK : ∀ t u : Fin 2 → Fˣ, K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u :=
    fun t u => (congrArg (fun c : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F) =>
      c (diagonalUnits t, diagonalUnits u)) he).symm.trans (hG t u)
  obtain ⟨P, rfl⟩ := exists_rankTwoParameter H hG hA (hilbertNormResiduePairing_skew hζ hH)
    (hilbertNormResiduePairing_radical hζ hH) ε χ hχ D hn ho
  have hp := P.rankTwo_irreducible hn hζ hA H hH hc ψ hψ he hG hg
  exact ⟨P, rfl, P.rankTwo_quotient_not_quasicuspidal hn (P.principalSeries hn)
    (𝟙 (P.principalSeries hn)) (fun v => ⟨v, rfl⟩) hp,
    P.isKPCharacterLift_rankTwoTransfer hn hζ K H hH hK hG hA hInd hp hi⟩

end Langlands.KazhdanPatterson
