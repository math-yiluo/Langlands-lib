import Langlands.Covering.KazhdanPatterson.KPSegmentBaseAvoidance
import Langlands.Covering.KazhdanPatterson.KPSegmentSplitProducts
import Langlands.Covering.KazhdanPatterson.KPProductExchangeMirror

/-! # Peeling the first or last member of a segment off a product of two segment representations

Let `Δ₁ = [a, b]_ρ` (with `a < b`) and `Δ₂` be cuspidal segments of the same rank such that no
member of `Δ₂` has the weak class of `ρν_ρ^a`. If `Z([a, a]_ρ)` commutes irreducibly with
`Z(Δ₂)` and `Z([a + 1, b]_ρ)` commutes irreducibly with `Z(Δ₂)`, then the products of
`Z(Δ₁)` and `Z(Δ₂)` in either order at the same central character are irreducible and
isomorphic (`KPProductCalculus.segmentPeelStep`). The same holds with the last member: if no
member of `Δ₂` has the weak class of `ρν_ρ^b` and `Z([b, b]_ρ)` and `Z([a, b - 1]_ρ)` each commute
irreducibly with `Z(Δ₂)` (`KPProductCalculus.segmentPeelEndStep`). -/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open GeneralLinear (BlockShape)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- Let `Δ₁ = [a, b]_ρ` with `a < b` and `Δ₂` be cuspidal segments of the same rank such that no
member of `Δ₂` has the weak class of `ρν_ρ^a`, and let `Z(Δ₁)`, `Z(Δ₂)`, `Z([a, a]_ρ)` and
`Z([a + 1, b]_ρ)` be segment representations (at any central characters). Let `W` be irreducible and a product both of
`(Z([a, a]_ρ), Z(Δ₂))` and of `(Z(Δ₂), Z([a, a]_ρ))`, and let `X` be irreducible and a product
both of `(Z([a + 1, b]_ρ), Z(Δ₂))` and of `(Z(Δ₂), Z([a + 1, b]_ρ))`. Then products `P₁₂` of
`(Z(Δ₁), Z(Δ₂))` and `P₂₁` of `(Z(Δ₂), Z(Δ₁))` at the same character are irreducible and
isomorphic. -/
theorem KPProductCalculus.segmentPeelStep (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hrev : KPSegmentSocleReversedHeadFor hn hA K H c D ε)
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (hlen : 1 < Δ₁.val.length)
    (hrank : Δ₂.val.rank = Δ₁.val.rank)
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
    hcalc.kpWeakSupportInSegmentMembers hfac (Δ₁.terminal 1 hlen) Δ₂ hrank h₃ hZT hZ₂ hX₁ hX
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


/-- Let `Δ₁ = [a, b]_ρ` with `b - a = q > 0` and `Δ₂` be cuspidal segments of the same rank such
that no member of `Δ₂` has the weak class of `ρν_ρ^b`, and let `Z(Δ₁)`, `Z(Δ₂)`,
`Z([a, b - 1]_ρ)` and `Z([b, b]_ρ)` be segment representations (at any central characters). Let
`W` be irreducible and a product both of `(Z([b, b]_ρ), Z(Δ₂))` and of `(Z(Δ₂), Z([b, b]_ρ))`,
and let `X` be irreducible and a product both of `(Z([a, b - 1]_ρ), Z(Δ₂))` and of
`(Z(Δ₂), Z([a, b - 1]_ρ))`. Then products `P₁₂` of `(Z(Δ₁), Z(Δ₂))` and `P₂₁` of
`(Z(Δ₂), Z(Δ₁))` at the same character are irreducible and isomorphic. -/
theorem KPProductCalculus.segmentPeelEndStep (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hrev : KPSegmentSocleReversedHeadFor hn hA K H c D ε)
    (Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε) {q : ℕ} (hq : 0 < q)
    (hqm : q < Δ₁.val.length) (hlast : Δ₁.val.length = q + 1)
    (hrank : Δ₂.val.rank = Δ₁.val.rank)
    (havoid : ∀ l : Fin Δ₂.val.shape.length,
      Δ₂.memberWeakClass l ≠ (Δ₁.terminal q hqm).memberWeakClass 0)
    {ω₁ : Subgroup.center ((K Δ₁.val.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {ω₂ : Subgroup.center ((K Δ₂.val.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    {ωI : Subgroup.center ((K (Δ₁.val.initial q hq).degree).pointwiseMul
      (determinantTwist H c)).Extension →* ℂˣ}
    {ωT : Subgroup.center ((K (Δ₁.val.terminal q hqm).degree).pointwiseMul
      (determinantTwist H c)).Extension →* ℂˣ}
    {Z₁ : KPGenuineSmoothRep.{u, u} ((K Δ₁.val.degree).pointwiseMul (determinantTwist H c))
      (D Δ₁.val.degree).topology ε}
    {Z₂ : KPGenuineSmoothRep.{u, u} ((K Δ₂.val.degree).pointwiseMul (determinantTwist H c))
      (D Δ₂.val.degree).topology ε}
    {ZI : KPGenuineSmoothRep.{u, u}
      ((K (Δ₁.val.initial q hq).degree).pointwiseMul (determinantTwist H c))
      (D (Δ₁.val.initial q hq).degree).topology ε}
    {ZT : KPGenuineSmoothRep.{u, u}
      ((K (Δ₁.val.terminal q hqm).degree).pointwiseMul (determinantTwist H c))
      (D (Δ₁.val.terminal q hqm).degree).topology ε}
    (hZ₁ : IsKPSegmentSocle hn hA K H c D ε Δ₁.val ω₁ Z₁)
    (hZ₂ : IsKPSegmentSocle hn hA K H c D ε Δ₂.val ω₂ Z₂)
    (hZI : IsKPSegmentSocle hn hA K H c D ε (Δ₁.val.initial q hq) ωI ZI)
    (hZT : IsKPSegmentSocle hn hA K H c D ε (Δ₁.val.terminal q hqm) ωT ZT)
    {s₂ s₃ N : ℕ}
    (h₂ : (Δ₁.val.terminal q hqm).degree + Δ₂.val.degree = s₂)
    (h₂' : Δ₂.val.degree + (Δ₁.val.terminal q hqm).degree = s₂)
    (h₃ : (Δ₁.val.initial q hq).degree + Δ₂.val.degree = s₃)
    (h₃' : Δ₂.val.degree + (Δ₁.val.initial q hq).degree = s₃)
    (hN : Δ₁.val.degree + Δ₂.val.degree = N) (hN' : Δ₂.val.degree + Δ₁.val.degree = N)
    {W : KPGenuineSmoothRep.{u, u} ((K s₂).pointwiseMul (determinantTwist H c))
      (D s₂).topology ε}
    {X : KPGenuineSmoothRep.{u, u} ((K s₃).pointwiseMul (determinantTwist H c))
      (D s₃).topology ε}
    (hW : letI := (D s₂).topology; W.obj.IsIrreducible)
    (hX : letI := (D s₃).topology; X.obj.IsIrreducible)
    {ωW : Subgroup.center ((K s₂).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    (hW₁ : IsKPInducedProduct hn hA K H c D ε
      (BlockShape.ofPair _ _ (Δ₁.val.terminal q hqm).degree_pos Δ₂.val.degree_pos h₂)
      Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
        (Δ₁.val.terminal q hqm).degree_pos Δ₂.val.degree_pos h₂ ZT Z₂) ωW W)
    (hW₂ : IsKPInducedProduct hn hA K H c D ε
      (BlockShape.ofPair _ _ Δ₂.val.degree_pos (Δ₁.val.terminal q hqm).degree_pos h₂')
      Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
        Δ₂.val.degree_pos (Δ₁.val.terminal q hqm).degree_pos h₂' Z₂ ZT) ωW W)
    {ωX : Subgroup.center ((K s₃).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ}
    (hX₁ : IsKPInducedProduct hn hA K H c D ε
      (BlockShape.ofPair _ _ (Δ₁.val.initial q hq).degree_pos Δ₂.val.degree_pos h₃)
      Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
        (Δ₁.val.initial q hq).degree_pos Δ₂.val.degree_pos h₃ ZI Z₂) ωX X)
    (hX₂ : IsKPInducedProduct hn hA K H c D ε
      (BlockShape.ofPair _ _ Δ₂.val.degree_pos (Δ₁.val.initial q hq).degree_pos h₃')
      Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
        ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
        Δ₂.val.degree_pos (Δ₁.val.initial q hq).degree_pos h₃' Z₂ ZI) ωX X)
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
  have h₁ : (Δ₁.val.initial q hq).degree + (Δ₁.val.terminal q hqm).degree =
      Δ₁.val.degree := Δ₁.val.initial_degree_add_terminal_degree q hq hqm
  have hI := hcalc.exists_initialSplit_product Δ₁.val Δ₁.property.1.1 Δ₁.property.1.2 q
    hq hqm hZ₁ hZI hZT
  have hI' := hcalc.exists_terminalSplit_product_of_socle hrev Δ₁.val Δ₁.property.1.1
    Δ₁.property.1.2 Δ₁.property.2 q hq hqm hZ₁ hZI hZT
  have hsupp : KPWeakSupportInSegmentMembers (Δ₁.initial q hq) Δ₂ X :=
    hcalc.kpWeakSupportInSegmentMembers hfac (Δ₁.initial q hq) Δ₂ hrank h₃ hZI hZ₂ hX₁ hX
  have hXavoid : KPAvoidsWeakClass hn hA K H c D ε X
      ((Δ₁.terminal q hqm).memberWeakClass 0) :=
    hsupp.kpAvoidsWeakClass_initial hq hqm havoid
  have hR : s₃ + (Δ₁.val.terminal q hqm).degree = N := by omega
  have hmult := hcrit.isKPProductJacquetMultiplicityOne_of_concentrated_right
    (Δ₁.val.terminal q hqm).degree_pos
    (by have := (Δ₁.val.initial q hq).degree_pos; omega : 0 < s₃) hR
    hZT.isIrreducible (IsKPSegmentSocle.terminal_last_concentrated hfac Δ₁ hqm hlast hZT) hX
    hXavoid ω
  exact hcalc.exchangeMirror (Δ₁.val.terminal q hqm).degree_pos
    (Δ₁.val.initial q hq).degree_pos Δ₂.val.degree_pos ((Nat.add_comm _ _).trans h₁) h₁
    h₂ h₂' h₃ h₃' hN hN' hZT.isIrreducible hZI.isIrreducible hZ₂.isIrreducible
    hZ₁.isIrreducible hW hX hI.choose_spec.1 hI'.choose_spec.1 hI.choose_spec.2
    hI'.choose_spec.2 hW₁ hW₂ hX₁ hX₂ hP₁₂ hP₂₁ hmult

end Langlands.KazhdanPatterson
