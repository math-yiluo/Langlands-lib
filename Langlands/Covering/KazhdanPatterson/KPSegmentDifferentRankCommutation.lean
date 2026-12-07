import Langlands.Covering.KazhdanPatterson.KPSegmentSingletonCommutation
import Langlands.Covering.KazhdanPatterson.KPWeakCuspidalSupportUnique
import Langlands.Covering.KazhdanPatterson.KPJacquetInductionSupportCriterionProof
import Langlands.Covering.KazhdanPatterson.KPProductAssociativityProof
import Langlands.Covering.KazhdanPatterson.KPOneBlockProductProof

/-! # Commutation of segments whose bases have different ranks

The peeling step of the module `KPSegmentPeelStep` assumes that the two segments have bases of
the same rank, because it computes weak cuspidal supports with
`KPProductCalculus.kpWeakSupportInSegmentMembers`. With the support computation for bases of any
ranks (`KPProductCalculus.kpWeakSupportInSegmentMembers_anyRanks`, module
`KPWeakCuspidalSupportUnique`) the same argument works without that assumption
(`KPProductCalculus.segmentPeelStep_anyRanks`,
`KPProductCalculus.segmentsCommute_of_peel_anyRanks`).

Weak classes of representations of covers of different ranks are different, so when the bases of
`Δ₁` and `Δ₂` have different ranks every avoidance hypothesis of the peeling step holds, and two
segments of length one commute by Kaplan, Lapid and Zou, Proposition 6.10(1)
(`KPProductCalculus.segmentsCommute_of_ne_adjacent_of_length_eq_one`). An induction on the sum
of the lengths, as in the proof of Lapid and Mínguez, Lemma A.7, then shows that `Z(Δ₁)` and
`Z(Δ₂)` commute (`KPProductCalculus.segmentsCommute_of_rank_ne`; for the Kazhdan–Patterson
covers `kpSegmentsCommute_of_rank_ne`). This is the case of Kaplan, Lapid and Zou,
Proposition 7.4, in which the segments lie on cuspidal lines of covers of different ranks; such
segments are never linked. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open GeneralLinear (BlockShape)

attribute [local instance] trivialCoefficientAction

universe u

section Calculus

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option hygiene false in
/-- Genuine smooth representations of the cover of `GL_s(F)`. -/
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

omit [NeZero n] in
/-- Members of cuspidal segments whose bases have different ranks have different weak
classes. -/
theorem KPCuspidalSegment.memberWeakClass_ne_of_rank_ne
    {Δ Δ' : KPCuspidalSegment.{u, u} hn hA K H c D ε} (hr : Δ.val.rank ≠ Δ'.val.rank)
    (i j : ℕ) : Δ.memberWeakClass i ≠ Δ'.memberWeakClass j :=
  fun h => hr (congrArg Sigma.fst h)

omit [NeZero n] in
/-- Twists `ρν_ρ^x` and `ρ'ν_{ρ'}^y` of the bases of cuspidal segments of different ranks have
different weak classes. -/
theorem KPCuspidalSegment.weakClassAt_ne_of_rank_ne
    {Δ Δ' : KPCuspidalSegment.{u, u} hn hA K H c D ε} (hr : Δ.val.rank ≠ Δ'.val.rank)
    (x y : ℤ) : Δ.weakClassAt x ≠ Δ'.weakClassAt y :=
  fun h => hr (congrArg Sigma.fst h)

/-- Let `Δ₁ = [a, b]_ρ` with `a < b` and `Δ₂` be cuspidal segments, whose bases may have
different ranks, such that no member of `Δ₂` has the weak class of `ρν_ρ^a`, and let `Z(Δ₁)`,
`Z(Δ₂)`, `Z([a, a]_ρ)` and `Z([a + 1, b]_ρ)` be segment representations (at any central
characters). Let `W` be irreducible and a product both of `(Z([a, a]_ρ), Z(Δ₂))` and of
`(Z(Δ₂), Z([a, a]_ρ))`, and let `X` be irreducible and a product both of `(Z([a + 1, b]_ρ), Z(Δ₂))`
and of `(Z(Δ₂), Z([a + 1, b]_ρ))`. Then products `P₁₂` of `(Z(Δ₁), Z(Δ₂))` and `P₂₁` of
`(Z(Δ₂), Z(Δ₁))` at the same character are irreducible and isomorphic. -/
theorem KPProductCalculus.segmentPeelStep_anyRanks
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hrev : KPSegmentSocleReversedHeadFor hn hA K H c D ε)
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (hlen : 1 < Δ₁.val.length)
    (havoid : ∀ l : Fin Δ₂.val.shape.length, Δ₂.memberWeakClass l ≠ Δ₁.memberWeakClass 0)
    {ω₁ : Subgroup.center ((K Δ₁.val.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {ω₂ : Subgroup.center ((K Δ₂.val.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {ωI : Subgroup.center ((K (Δ₁.val.initial 1 Nat.one_pos).degree).pointwiseMul
      (determinantTwist H c)).Extension →* ℂˣ}
    {ωT : Subgroup.center ((K (Δ₁.val.terminal 1 hlen).degree).pointwiseMul
      (determinantTwist H c)).Extension →* ℂˣ}
    {Z₁ : KPGenuineSmoothRep.{u, u} ((K Δ₁.val.degree).pointwiseMul (determinantTwist H c))
      (D Δ₁.val.degree).topology ε}
    {Z₂ : KPGenuineSmoothRep.{u, u} ((K Δ₂.val.degree).pointwiseMul (determinantTwist H c))
      (D Δ₂.val.degree).topology ε}
    {ZI : KPGenuineSmoothRep.{u, u}
      ((K (Δ₁.val.initial 1 Nat.one_pos).degree).pointwiseMul (determinantTwist H c))
      (D (Δ₁.val.initial 1 Nat.one_pos).degree).topology ε}
    {ZT : KPGenuineSmoothRep.{u, u}
      ((K (Δ₁.val.terminal 1 hlen).degree).pointwiseMul (determinantTwist H c))
      (D (Δ₁.val.terminal 1 hlen).degree).topology ε}
    (hZ₁ : IsKPSegmentSocle hn hA K H c D ε Δ₁.val ω₁ Z₁)
    (hZ₂ : IsKPSegmentSocle hn hA K H c D ε Δ₂.val ω₂ Z₂)
    (hZI : IsKPSegmentSocle hn hA K H c D ε (Δ₁.val.initial 1 Nat.one_pos) ωI ZI)
    (hZT : IsKPSegmentSocle hn hA K H c D ε (Δ₁.val.terminal 1 hlen) ωT ZT)
    {s₂ s₃ N : ℕ}
    (h₂ : (Δ₁.val.initial 1 Nat.one_pos).degree + Δ₂.val.degree = s₂)
    (h₂' : Δ₂.val.degree + (Δ₁.val.initial 1 Nat.one_pos).degree = s₂)
    (h₃ : (Δ₁.val.terminal 1 hlen).degree + Δ₂.val.degree = s₃)
    (h₃' : Δ₂.val.degree + (Δ₁.val.terminal 1 hlen).degree = s₃)
    (hN : Δ₁.val.degree + Δ₂.val.degree = N) (hN' : Δ₂.val.degree + Δ₁.val.degree = N)
    {W : KPGenuineSmoothRep.{u, u} ((K s₂).pointwiseMul (determinantTwist H c))
      (D s₂).topology ε}
    {X : KPGenuineSmoothRep.{u, u} ((K s₃).pointwiseMul (determinantTwist H c))
      (D s₃).topology ε}
    (hW : letI := (D s₂).topology; W.obj.IsIrreducible)
    (hX : letI := (D s₃).topology; X.obj.IsIrreducible)
    {ωW : Subgroup.center ((K s₂).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    (hW₁ : IsKPInducedProduct hn hA K H c D ε
      (BlockShape.ofPair _ _ (Δ₁.val.initial 1 Nat.one_pos).degree_pos Δ₂.val.degree_pos h₂)
      Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
        (Δ₁.val.initial 1 Nat.one_pos).degree_pos Δ₂.val.degree_pos h₂ ZI Z₂) ωW W)
    (hW₂ : IsKPInducedProduct hn hA K H c D ε
      (BlockShape.ofPair _ _ Δ₂.val.degree_pos (Δ₁.val.initial 1 Nat.one_pos).degree_pos h₂')
      Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
        Δ₂.val.degree_pos (Δ₁.val.initial 1 Nat.one_pos).degree_pos h₂' Z₂ ZI) ωW W)
    {ωX : Subgroup.center ((K s₃).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    (hX₁ : IsKPInducedProduct hn hA K H c D ε
      (BlockShape.ofPair _ _ (Δ₁.val.terminal 1 hlen).degree_pos Δ₂.val.degree_pos h₃)
      Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
        (Δ₁.val.terminal 1 hlen).degree_pos Δ₂.val.degree_pos h₃ ZT Z₂) ωX X)
    (hX₂ : IsKPInducedProduct hn hA K H c D ε
      (BlockShape.ofPair _ _ Δ₂.val.degree_pos (Δ₁.val.terminal 1 hlen).degree_pos h₃')
      Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
        Δ₂.val.degree_pos (Δ₁.val.terminal 1 hlen).degree_pos h₃' Z₂ ZT) ωX X)
    {ω : Subgroup.center ((K N).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {P₁₂ P₂₁ : KPGenuineSmoothRep.{u, u} ((K N).pointwiseMul (determinantTwist H c))
      (D N).topology ε}
    (hP₁₂ : IsKPInducedProduct hn hA K H c D ε
      (BlockShape.ofPair _ _ Δ₁.val.degree_pos Δ₂.val.degree_pos hN) Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
        Δ₁.val.degree_pos Δ₂.val.degree_pos hN Z₁ Z₂) ω P₁₂)
    (hP₂₁ : IsKPInducedProduct hn hA K H c D ε
      (BlockShape.ofPair _ _ Δ₂.val.degree_pos Δ₁.val.degree_pos hN') Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
        Δ₂.val.degree_pos Δ₁.val.degree_pos hN' Z₂ Z₁) ω P₂₁) :
    (letI := (D N).topology; P₁₂.obj.IsIrreducible) ∧
      (letI := (D N).topology; P₂₁.obj.IsIrreducible) ∧ Nonempty (P₁₂ ≅ P₂₁) := by
  have h₁ : (Δ₁.val.initial 1 Nat.one_pos).degree + (Δ₁.val.terminal 1 hlen).degree =
      Δ₁.val.degree := Δ₁.val.initial_degree_add_terminal_degree 1 Nat.one_pos hlen
  have hI := hcalc.exists_initialSplit_product Δ₁.val Δ₁.property.1.1 Δ₁.property.1.2 1
    Nat.one_pos hlen hZ₁ hZI hZT
  have hI' := hcalc.exists_terminalSplit_product_of_socle hrev Δ₁.val Δ₁.property.1.1
    Δ₁.property.1.2 Δ₁.property.2 1 Nat.one_pos hlen hZ₁ hZI hZT
  have hsupp : KPWeakSupportInSegmentMembers (Δ₁.terminal 1 hlen) Δ₂ X :=
    hcalc.kpWeakSupportInSegmentMembers_anyRanks (Δ₁.terminal 1 hlen) Δ₂ h₃ hZT hZ₂ hX₁ hX
  have hXavoid : KPAvoidsWeakClass hn hA K H c D ε X (Δ₁.memberWeakClass 0) :=
    hsupp.kpAvoidsWeakClass_terminal hlen Nat.one_pos havoid
  have hR : (Δ₁.val.initial 1 Nat.one_pos).degree + s₃ = N := by omega
  have hmult := hcrit.isKPProductJacquetMultiplicityOne_of_concentrated
    (Δ₁.val.initial 1 Nat.one_pos).degree_pos
    (by have := (Δ₁.val.terminal 1 hlen).degree_pos; omega : 0 < s₃) hR
    hZI.isIrreducible (IsKPSegmentSocle.initial_one_concentrated hfac Δ₁ hZI) hX hXavoid ω
  exact hcalc.exchange (Δ₁.val.initial 1 Nat.one_pos).degree_pos
    (Δ₁.val.terminal 1 hlen).degree_pos Δ₂.val.degree_pos h₁ ((Nat.add_comm _ _).trans h₁)
    h₂ h₂' h₃ h₃' hN hN' hZI.isIrreducible hZT.isIrreducible hZ₂.isIrreducible
    hZ₁.isIrreducible hW hX hI.choose_spec.1 hI'.choose_spec.1 hI.choose_spec.2
    hI'.choose_spec.2 hW₁ hW₂ hX₁ hX₂ hP₁₂ hP₂₁ hmult

/-- Peeling the beginning, for bases of any ranks: let `Δ₁ = [a, b]_ρ` with `a < b` and `Δ₂` be
cuspidal segments such that no member of `Δ₂` has the weak class of `ρν_ρ^a`. If `Z([a, a]_ρ)`
and `Z([a + 1, b]_ρ)` each commute with `Z(Δ₂)`, then `Z(Δ₁)` commutes with `Z(Δ₂)`. -/
theorem KPProductCalculus.segmentsCommute_of_peel_anyRanks
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hrev : KPSegmentSocleReversedHeadFor hn hA K H c D ε)
    (hex : KPSegmentSocleExistsFor hn hA K H c D ε)
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (hlen : 1 < Δ₁.val.length)
    (havoid : ∀ l : Fin Δ₂.val.shape.length, Δ₂.memberWeakClass l ≠ Δ₁.memberWeakClass 0)
    (hI : KPSegmentsCommute hn hA K H c D ε (Δ₁.initial 1 Nat.one_pos) Δ₂)
    (hT : KPSegmentsCommute hn hA K H c D ε (Δ₁.terminal 1 hlen) Δ₂) :
    KPSegmentsCommute hn hA K H c D ε Δ₁ Δ₂ := by
  intro ω₁ ω₂ Z₁ Z₂ hZ₁ hZ₂ N hN hN' ω P₁₂ P₂₁ hP₁₂ hP₂₁
  obtain ⟨ωI, ZI, hZI⟩ := hex (Δ₁.initial 1 Nat.one_pos)
  obtain ⟨ωT, ZT, hZT⟩ := hex (Δ₁.terminal 1 hlen)
  obtain ⟨ωW, W, hW, hW₁, hW₂⟩ :=
    hcalc.exists_isKPCommutingProduct hI hZI hZ₂ rfl (Nat.add_comm _ _)
  obtain ⟨ωX, X, hX, hX₁, hX₂⟩ :=
    hcalc.exists_isKPCommutingProduct hT hZT hZ₂ rfl (Nat.add_comm _ _)
  exact hcalc.segmentPeelStep_anyRanks hcrit hfac hrev Δ₁ Δ₂ hlen havoid hZ₁ hZ₂ hZI hZT _ _ _ _
    hN hN' hW hX hW₁ hW₂ hX₁ hX₂ hP₁₂ hP₂₁

/-- Cuspidal segments whose bases have different ranks commute. The proof is an induction on the
sum of the lengths in the manner of Lapid and Mínguez, Lemma A.7: the first member of a segment
of length at least two is peeled off by `KPProductCalculus.segmentsCommute_of_peel_anyRanks`,
whose avoidance hypothesis holds because weak classes on covers of different ranks differ, and
two segments of length one commute by
`KPProductCalculus.segmentsCommute_of_ne_adjacent_of_length_eq_one`. -/
theorem KPProductCalculus.segmentsCommute_of_rank_ne
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hrev : KPSegmentSocleReversedHeadFor hn hA K H c D ε)
    (hex : KPSegmentSocleExistsFor hn hA K H c D ε)
    (hpair : KPCuspidalPairCriterionFor hn hA K H c D ε)
    (hcomm : KPIrreducibleProductCommutationFor hn hA K H c D ε)
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (hrank : Δ₂.val.rank ≠ Δ₁.val.rank) :
    KPSegmentsCommute hn hA K H c D ε Δ₁ Δ₂ := by
  suffices h : ∀ (m : ℕ) (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε),
      Δ₁.val.length + Δ₂.val.length = m → Δ₂.val.rank ≠ Δ₁.val.rank →
      KPSegmentsCommute hn hA K H c D ε Δ₁ Δ₂ from h _ Δ₁ Δ₂ rfl hrank
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro Δ₁ Δ₂ hm hrank
    have h₁pos := Δ₁.val.length_pos
    have h₂pos := Δ₂.val.length_pos
    by_cases h₁ : 1 < Δ₁.val.length
    · have hIl : (Δ₁.initial 1 Nat.one_pos).val.length = 1 := rfl
      have hTl : (Δ₁.terminal 1 h₁).val.length = Δ₁.val.length - 1 := rfl
      exact hcalc.segmentsCommute_of_peel_anyRanks hcrit hfac hrev hex Δ₁ Δ₂ h₁
        (fun _ => KPCuspidalSegment.memberWeakClass_ne_of_rank_ne hrank _ _)
        (ih _ (by omega) _ _ rfl hrank) (ih _ (by omega) _ _ rfl hrank)
    · by_cases h₂ : 1 < Δ₂.val.length
      · have hIl : (Δ₂.initial 1 Nat.one_pos).val.length = 1 := rfl
        have hTl : (Δ₂.terminal 1 h₂).val.length = Δ₂.val.length - 1 := rfl
        exact (hcalc.segmentsCommute_of_peel_anyRanks hcrit hfac hrev hex Δ₂ Δ₁ h₂
          (fun _ => KPCuspidalSegment.memberWeakClass_ne_of_rank_ne (Ne.symm hrank) _ _)
          (ih _ (by omega) _ _ rfl (Ne.symm hrank))
          (ih _ (by omega) _ _ rfl (Ne.symm hrank))).symm
      · exact hcalc.segmentsCommute_of_ne_adjacent_of_length_eq_one hpair hcomm (by omega)
          (by omega) (fun _ _ => KPCuspidalSegment.weakClassAt_ne_of_rank_ne hrank _ _)
          (fun _ _ => KPCuspidalSegment.weakClassAt_ne_of_rank_ne (Ne.symm hrank) _ _)

end Calculus

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

include hH hψ in
/-- For the Kazhdan–Patterson covers, cuspidal segments whose bases have different ranks
commute. -/
theorem kpSegmentsCommute_of_rank_ne
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
      H c D ε)
    (hrank : Δ₂.val.rank ≠ Δ₁.val.rank) :
    KPSegmentsCommute hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0) H c D ε
      Δ₁ Δ₂ :=
  (kpProductCalculus kpProductAssociativity kpOneBlockProduct F n hζ hn hA H hH c hc ψ hψ D
    ε).segmentsCommute_of_rank_ne
    (kpJacquetInductionSupportCriterionFor kpJacquetInductionSupportCriterion F n hζ hn hA H hH
      c hc ψ hψ D ε)
    (kpTensorFactorsFor_of_kp F n hζ hn hA H hH c hc ψ hψ D ε)
    (kpSegmentSocleReversedHeadFor hζ H hH hn hA c hc ψ hψ D ε)
    (kpSegmentSocleExistsFor hζ H hH hn hA c hc ψ hψ D ε)
    (kpCuspidalPairCriterionFor hζ H hH hn hA c hc ψ hψ D ε)
    (kpIrreducibleProductCommutationFor hζ H hH hn hA c hc ψ hψ D ε) Δ₁ Δ₂ hrank

end Family

end Langlands.KazhdanPatterson
