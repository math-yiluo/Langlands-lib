import Langlands.Covering.KazhdanPatterson.KPOppositeEllipticValues
import Langlands.Covering.KazhdanPatterson.KPRankTwoExceptionalTransferStatement

/-! # Reduction of exceptional transfer to the special constituent -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar permutation)
open GeneralLinear.Iwasawa (diagonalUnits)
open KTheory MeasureTheory
open NormalizedTwoCocycle.Extension (projection projection_surjective inl)
open Classification (HasScalarCharacter)

attribute [local instance] trivialCoefficientAction

/-- The subrepresentations of the two decreasing inductions match by character lifting. -/
def KPRankTwoSpecialTransferStatement : Prop :=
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
    IsOpen (η.ker : Set Fˣ) → (∀ z : rootsOfUnity n F, η z = 1) →
    χ 0 = η * rankTwoHalfNorm F → χ 1 = η / rankTwoHalfNorm F →
    ∀ (Q : KPPrincipalSeriesCharacter G D ε) (S L : KPGenuineSmoothRep.{0,0} G D.topology ε)
      (X Z : SmoothRep.{0,0,0} ℂ (GeneralLinear 2 F)),
    IsRankTwoExceptionalSequence hn P Q S L → IsRankTwoSpecialPair χ X Z →
    letI := D.topology
    IsKPCharacterLift hn K H 0 D ε S.obj.representation X.representation


private theorem adjacent {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {χ : Fin 2 → Fˣ →* ℂˣ} {η : Fˣ →* ℂˣ}
    (h₀ : χ 0 = η * rankTwoHalfNorm F) (h₁ : χ 1 = η / rankTwoHalfNorm F) :
    χ 0 = χ 1 * kpAbsoluteValueCharacter F := by
  have h {A : Type} [CommGroup A] (a b : A) : a * b = a / b * b ^ 2 := by
    rw [sq, ← _root_.mul_assoc, div_mul_cancel]
  rw [h₀, h₁, ← rankTwoHalfNorm_sq]
  exact h η (rankTwoHalfNorm F)

set_option maxHeartbeats 3200000 in
/-- Exact subtraction supplies the ascending lift. Elliptic separation and the discrete
correspondence exclude essential square-integrability of the ascending genuine socle. -/
theorem rankTwoExceptionalTransfer_of_specialTransfer (hmet : KPMetaplecticCorrespondenceStatement)
    (hInd : KPCoverInducedCharacterFormulaStatement.{0,0}) (hsp : KPRankTwoSpecialTransferStatement) :
    KPRankTwoExceptionalTransferStatement := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH hc ψ hψ K G D ε P η χ ho hz hp
  let := D.topology
  let := D.isTopologicalGroup
  let C := G.Extension ⧸ Subgroup.center G.Extension
  let : MeasurableSpace C := borel C
  let : BorelSpace C := ⟨rfl⟩
  have hG := rankTwo_untwisted_diagonal hn hA H hζ hH hc ψ hψ
  have he : G = K := rankTwo_zero_twist H K
  have hs := hsp F n hζ hn hA H hH hc ψ hψ D ε
  rcases hp with ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩
  · obtain ⟨g, hg⟩ := projection_surjective G (permutation 2 F Fin.revPerm)
    obtain ⟨L, hL⟩ := P.rankTwo_exceptional_head hn H hA hG hζ hH hc ψ hψ he η h₀ h₁ hg
    obtain ⟨S, hS⟩ := hL.exists_sequence
    obtain ⟨X, Z, hXZ⟩ := exists_rankTwoSpecialPair χ (P.rankTwoParameter_open H hG hn hA)
      (adjacent h₀ h₁)
    exact ⟨S, _, _, _, X.representation, hS.2.1, hXZ.1.1,
      hs P η ho hz h₀ h₁ _ S L X Z hS hXZ, fun _ => hXZ.2⟩
  obtain ⟨Q, L, hq₀, hq₁, hL⟩ := P.rankTwo_exceptional_socle hn H hA hG hζ hH hc ψ hψ he η h₁ h₀
  obtain ⟨S, hS⟩ := hL.exists_sequence
  let ξ := Q.rankTwoParameter H hG hA
  have hξ : ξ ∘ Fin.rev = χ := by
    funext i
    fin_cases i
    · exact hq₁.trans h₀.symm
    · exact hq₀.trans h₁.symm
  have hK (t u : Fin 2 → Fˣ) : K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u := by
    have h := hG t u
    rw [rankTwo_zero_twist] at h
    exact h
  have hop := Q.rankTwoParameter_open H hG hn hA
  obtain ⟨X, Z, hXZ⟩ := exists_rankTwoSpecialPair ξ hop (adjacent hq₀ hq₁)
  have hX := hs Q η ho hz hq₀ hq₁ P S L X Z hS hXZ
  have hZ := (rankTwo_exceptional_lift_iff hn hζ K H hH hK Q hG hA hInd hS hXZ.1).mp hX
  have hz' := hXZ.1.2.1
  rw [hξ] at hz'
  refine ⟨L, _, _, _, Z.representation, hL.1, hz', hZ, fun hd => False.elim ?_⟩
  let ω := χ 0 * χ 1
  have hw (a : rootsOfUnity n F) : ω a.val = 1 := by
    rw [show ω = χ 0 * χ 1 from rfl, MonoidHom.mul_apply, P.rankTwoParameter_root H hG hA 0 a,
      P.rankTwoParameter_root H hG hA 1 a, one_mul]
  have ha (a : rootsOfUnity n F) : P.rankTwoAmbientCharacter ⟨inl G a, G.inl_mem_center a⟩ = ε.val a :=
    P.coefficient a
  obtain ⟨j, hj, _⟩ := hL.1.2
  obtain ⟨i, hi, _⟩ := hz'.2
  have hsc : HasScalarCharacter Z.representation scalar ω :=
    (rankTwoLinearPrincipal_scalar χ).of_injective i hi
  obtain ⟨W, _, _, π, ⟨_, hπ, hscalar⟩, hl, _⟩ :=
    (hmet F n hζ hn hA H hH 2 (by decide) 0 hc ψ hψ D ε ω P.rankTwoAmbientCharacter ha
      (P.rankTwoAmbientCharacter_power H hG hA)).2 L
        ⟨hL.1.1, hd, (P.rankTwoAmbientCharacter_action hn).of_injective j hj⟩
  exact IsKPCharacterLift.not_discrete_of_special_quotient hζ hn hA K H hH hG ε ω hw D ξ hop hXZ
    hscalar hsc hl hZ hπ

end Langlands.KazhdanPatterson
