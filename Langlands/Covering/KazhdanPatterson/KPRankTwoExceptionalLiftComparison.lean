import Langlands.Covering.KazhdanPatterson.KPRankTwoExceptionalSequence
import Langlands.Covering.KazhdanPatterson.KPCharacterLiftSubtraction
import Langlands.Covering.KazhdanPatterson.KPRankTwoPrincipalTransfer

/-! # Equivalence of the two rank-two constituent lift identities -/

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa (diagonalUnits)
open Classification (IsIrreducibleSocle)
open KTheory
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

/-- The two ordinary socles, with the first embedding in the induction and the
other its quotient. -/
def IsRankTwoLinearSequence {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (χ : Fin 2 → Fˣ →* ℂˣ)
    (X Z : SmoothRep.{0,0,0} ℂ (GeneralLinear 2 F)) : Prop :=
  IsIrreducibleSocle (rankTwoLinearPrincipal χ) X.representation ∧
  IsIrreducibleSocle (rankTwoLinearPrincipal (χ ∘ Fin.rev)) Z.representation ∧
  ∃ (j : X.representation.IntertwiningMap (rankTwoLinearPrincipal χ))
    (q : (rankTwoLinearPrincipal χ).IntertwiningMap Z.representation),
    Function.Injective j ∧ Function.Surjective q ∧ Function.Exact j q

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} [NeZero n] (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
  (K : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (hK : ∀ t u : Fin 2 → Fˣ, K (diagonalUnits t, diagonalUnits u) = torusPairing H 0 t u)


variable {D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H 0)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (P : KPPrincipalSeriesCharacter (K.pointwiseMul (determinantTwist H 0)) D ε)
  (hσ : ∀ t u : Fin 2 → Fˣ, (K.pointwiseMul (determinantTwist H 0)) (diagonalUnits t, diagonalUnits u) =
    torusPairing H 0 t u)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hInd : KPCoverInducedCharacterFormulaStatement.{0,0})

include hH hK hInd

/-- The character identity holds for the two full inductions, including at the
reducibility points. -/
theorem KPPrincipalSeriesCharacter.rankTwo_lift_identity :
    letI := D.topology
    HasKPCharacterLiftIdentity hn K H 0 D ε (P.principalSeries hn).obj.representation
      (P.rankTwoTransfer K H hσ hA) := by
  let := D.topology
  let χ := P.rankTwoParameter H hσ hA
  have ho := P.rankTwoParameter_open H hσ hn hA
  obtain ⟨b, hb⟩ := rankTwoLinearPrincipal_transform hn hζ K H hH hK ε χ ho
  refine ⟨P.isAdmissible_principalSeries hn, rankTwoLinearPrincipal_admissible χ ho, fun x hr => ?_⟩
  obtain ⟨a, ha, he⟩ := P.rankTwo_principal_star hn hζ K H hH hK hσ hA hInd x hr
  refine ⟨a, b, ha, (hb x hr).1, ?_⟩
  rw [he.unique (hb x hr).2 hr, kpStarCharacterTransform, mul_comm, div_mul_cancel₀ _
    (Complex.ofReal_ne_zero.mpr (kpWeylDiscriminantFactor_pos hr).ne')]

set_option maxHeartbeats 2200000 in
/-- Given the two short exact sequences, matching the subrepresentations by lifting
is equivalent to matching the quotients. -/
theorem rankTwo_exceptional_lift_iff
    {Q : KPPrincipalSeriesCharacter (K.pointwiseMul (determinantTwist H 0)) D ε}
    {S L : KPGenuineSmoothRep.{0,0} (K.pointwiseMul (determinantTwist H 0)) D.topology ε}
    {X Z : SmoothRep.{0,0,0} ℂ (GeneralLinear 2 F)} (h : IsRankTwoExceptionalSequence hn P Q S L)
    (ho : IsRankTwoLinearSequence (P.rankTwoParameter H hσ hA) X Z) :
    letI := D.topology
    IsKPCharacterLift hn K H 0 D ε S.obj.representation X.representation ↔
    IsKPCharacterLift hn K H 0 D ε L.obj.representation Z.representation := by
  let := D.topology
  let χ := P.rankTwoParameter H hσ hA
  have hop := P.rankTwoParameter_open H hσ hn hA
  let Y := SmoothRep.of (rankTwoLinearPrincipal χ) (rankTwoLinearPrincipal_admissible χ hop).1
  let V := (P.principalSeries hn).obj
  have hm := P.rankTwo_lift_identity hn hζ K H hH hK hσ hA hInd
  obtain ⟨hL, hS, j, q, hj, hq, he⟩ := h
  obtain ⟨hX, hZ, i, p, hi, hp, hf⟩ := ho
  have hv : SmoothRep.IsShortExact (A := S.obj) (B := V) (C := L.obj) j q :=
    ⟨hj, hq, Submodule.ext fun v => (he v).symm⟩
  have hy : SmoothRep.IsShortExact (A := X) (B := Y) (C := Z) i p :=
    ⟨hi, hp, Submodule.ext fun v => (hf v).symm⟩
  constructor
  · intro hs
    obtain ⟨jL, hjL, _⟩ := hL.1.2
    obtain ⟨jZ, hjZ, _⟩ := hZ.2
    have haL := isAdmissible_of_injective jL hjL (Q.isAdmissible_principalSeries hn)
    have haZ := isAdmissible_of_injective jZ hjZ
      (rankTwoLinearPrincipal_admissible (χ ∘ Fin.rev) (fun k => hop (Fin.rev k)))
    have hh := HasKPCharacterLiftIdentity.sub (A := S.obj) (B := V) (C := L.obj)
      (X := X) (Y := Y) (Z := Z) hm hs.2.2.2 haL haZ (Or.inl ⟨j, q, hv⟩) (Or.inl ⟨i, p, hy⟩)
    exact hh.lift hL.1.1 L.property hZ.1
  · intro hl
    have haS := isAdmissible_of_injective j hj (P.isAdmissible_principalSeries hn)
    have haX := isAdmissible_of_injective i hi (rankTwoLinearPrincipal_admissible χ hop)
    have hh := HasKPCharacterLiftIdentity.sub (A := L.obj) (B := V) (C := S.obj)
      (X := Z) (Y := Y) (Z := X) hm hl.2.2.2 haS haX (Or.inr ⟨j, q, hv⟩) (Or.inr ⟨i, p, hy⟩)
    exact hh.lift hS.1 S.property hX.1

end Langlands.KazhdanPatterson
