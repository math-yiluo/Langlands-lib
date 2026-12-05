import Langlands.Covering.KazhdanPatterson.KPSegmentEmbedding
import Langlands.Covering.KazhdanPatterson.KPSegmentReverseTensor
import Langlands.Covering.KazhdanPatterson.KPSegmentSocleHeadStatement
import Langlands.Representation.Classification.SegmentHeadDecreasingSocle
import Langlands.Representation.Classification.HeadTargetTransport
import Langlands.Representation.Classification.SegmentSocleDecreasingHead

/-! # Segment representations and products of subsegment representations in decreasing order -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (IsIrreducibleSocle IsIrreducibleHead)

attribute [local instance] trivialCoefficientAction

universe u

section Defs

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s : ℕ, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- `Z` is the irreducible cosocle of the decreasing product `(ρ ν_ρ ^ b × ⋯ × ρ ν_ρ ^ a)_ω` of
the segment `Δ = [a, b]_ρ`: for some map of extensions `m` and some metaplectic tensor product
`τ'` of `(ρ ν_ρ ^ b, …, ρ ν_ρ ^ a)` for `ω` on the covered Levi of `Δ.shape`, `Z` is irreducible
and is a quotient of the normalized induction of `τ'`, and every irreducible quotient of that
induction has the same kernel. By Kaplan, Lapid and Zou, Proposition 7.2, the representations
`Z(Δ)_ω` have this property. -/
def IsKPSegmentReversedHead
    (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (ω : Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (Z : letI := (D Δ.degree).topology;
      GenuineSmoothRep.{u, u, u} (inl ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε) :
    Prop :=
  ∃ (m : NormalizedTwoCocycle.MapData
        (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c)
        ((K Δ.degree).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
        (Δ.shape.leviEmbedding F))
    (τ' : letI := (D Δ.degree).topology;
      GenuineSmoothRep.{u, u, u}
        (leviPreimageCoefficientInclusion Δ.shape
          ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε),
    IsGenuineMetaplecticTensorProduct Δ.shape n
        ((K Δ.degree).pointwiseMul (determinantTwist H c)) hn (D Δ.degree) ε
        (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i)) Δ.length_pos
        Δ.factorsDown ω τ' ∧
      (letI := (D Δ.degree).topology;
        IsIrreducibleHead
          ((kpNormalizedInduction ((K Δ.degree).pointwiseMul (determinantTwist H c)) (D Δ.degree)
            hn ε Δ.shape).obj τ').obj.representation
          Z.obj.representation)

/-- `L` is the irreducible socle of the decreasing product `(ρ ν_ρ ^ b × ⋯ × ρ ν_ρ ^ a)_ω` of
the segment `Δ = [a, b]_ρ`: for some map of extensions `m` and some metaplectic tensor product
`τ'` of `(ρ ν_ρ ^ b, …, ρ ν_ρ ^ a)` for `ω` on the covered Levi of `Δ.shape`, `L` is irreducible
and embeds in the normalized induction of `τ'`, and every irreducible subrepresentation of that
induction is the image of `L`. By Kaplan, Lapid and Zou, Proposition 7.2, the representations
`L(Δ)_ω` have this property. -/
def IsKPSegmentReversedSocle
    (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (ω : Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (L : letI := (D Δ.degree).topology;
      GenuineSmoothRep.{u, u, u} (inl ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε) :
    Prop :=
  ∃ (m : NormalizedTwoCocycle.MapData
        (blockLeviCocycle Δ.shape (fun i => K (Δ.shape.size i)) H c)
        ((K Δ.degree).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
        (Δ.shape.leviEmbedding F))
    (τ' : letI := (D Δ.degree).topology;
      GenuineSmoothRep.{u, u, u}
        (leviPreimageCoefficientInclusion Δ.shape
          ((K Δ.degree).pointwiseMul (determinantTwist H c))) ε),
    IsGenuineMetaplecticTensorProduct Δ.shape n
        ((K Δ.degree).pointwiseMul (determinantTwist H c)) hn (D Δ.degree) ε
        (fun i => K (Δ.shape.size i)) H c m hA (fun i => D (Δ.shape.size i)) Δ.length_pos
        Δ.factorsDown ω τ' ∧
      (letI := (D Δ.degree).topology;
        IsIrreducibleSocle
          ((kpNormalizedInduction ((K Δ.degree).pointwiseMul (determinantTwist H c)) (D Δ.degree)
            hn ε Δ.shape).obj τ').obj.representation
          L.obj.representation)

end Defs

section Embedding

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

/-- For `0 < q < b - a + 1`, a representation `Z([a, b]_ρ)_ω` with the decreasing-product
cosocle property `IsKPSegmentReversedHead` is a quotient of the normalized induction, along the
ordered shape `(deg [a + q, b]_ρ, deg [a, a + q - 1]_ρ)`, of any metaplectic tensor product for
`ω` of representations `Z([a + q, b]_ρ)` and `Z([a, a + q - 1]_ρ)` with the same property; the
quotient map comes from induction in stages. -/
theorem KPSegment.isQuotient_terminalSplit_of_isKPSegmentReversedHead
    (hAs : KPProductAssociativityFor hn hA K H c D ε)
    (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (hb : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (hqc : letI := (D Δ.rank).topology;
      IsKPQuasicuspidal ((K Δ.rank).pointwiseMul (determinantTwist H c)) (D Δ.rank) hn
        Δ.base.obj.representation)
    (q : ℕ) (hq : 0 < q) (hqm : q < Δ.length)
    (ω : Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (ωT : Subgroup.center
      ((K (Δ.terminal q hqm).degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (ωI : Subgroup.center
      ((K (Δ.initial q hq).degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (Z : KPGenuineSmoothRep.{u, u} ((K Δ.degree).pointwiseMul (determinantTwist H c))
      (D Δ.degree).topology ε)
    (ZT : KPGenuineSmoothRep.{u, u}
      ((K (Δ.terminal q hqm).degree).pointwiseMul (determinantTwist H c))
      (D (Δ.terminal q hqm).degree).topology ε)
    (ZI : KPGenuineSmoothRep.{u, u}
      ((K (Δ.initial q hq).degree).pointwiseMul (determinantTwist H c))
      (D (Δ.initial q hq).degree).topology ε)
    (hZ : IsKPSegmentReversedHead hn hA K H c D ε Δ ω Z)
    (hZT : IsKPSegmentReversedHead hn hA K H c D ε (Δ.terminal q hqm) ωT ZT)
    (hZI : IsKPSegmentReversedHead hn hA K H c D ε (Δ.initial q hq) ωI ZI)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.ofPair (Δ.terminal q hqm).degree (Δ.initial q hq).degree
        (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
        ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm)))
        (fun i => K ((BlockShape.ofPair (Δ.terminal q hqm).degree (Δ.initial q hq).degree
        (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
        ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm))).size i)) H c)
      ((K Δ.degree).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
      ((BlockShape.ofPair (Δ.terminal q hqm).degree (Δ.initial q hq).degree
        (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
        ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm))).leviEmbedding
        F))
    (τ : KPGenuineLeviSmoothRep.{u, u} ((K Δ.degree).pointwiseMul (determinantTwist H c))
      (D Δ.degree).topology ε (BlockShape.ofPair (Δ.terminal q hqm).degree
        (Δ.initial q hq).degree (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
        ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm))))
    (hτ : IsGenuineMetaplecticTensorProduct
      (BlockShape.ofPair (Δ.terminal q hqm).degree (Δ.initial q hq).degree
        (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
        ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm))) n
      ((K Δ.degree).pointwiseMul (determinantTwist H c)) hn (D Δ.degree) ε
      (fun i => K ((BlockShape.ofPair (Δ.terminal q hqm).degree (Δ.initial q hq).degree
        (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
        ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm))).size i)) H c
      m hA
      (fun i => D ((BlockShape.ofPair (Δ.terminal q hqm).degree (Δ.initial q hq).degree
        (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
        ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm))).size i))
      Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
          ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
        (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
        ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm)) ZT ZI) ω τ) :
    letI := (D Δ.degree).topology
    Z.obj.IsQuotient ((kpNormalizedInduction
      ((K Δ.degree).pointwiseMul (determinantTwist H c)) (D Δ.degree) hn ε
      (BlockShape.ofPair (Δ.terminal q hqm).degree (Δ.initial q hq).degree
        (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
        ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm)))).obj τ).obj := by
  let _ : TopologicalSpace ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension :=
    (D Δ.degree).topology
  obtain ⟨mZ, τZ, hτZ, hheadZ⟩ := hZ
  obtain ⟨mT, τT, hτT, hheadT⟩ := hZT
  obtain ⟨mI, τI, hτI, hheadI⟩ := hZI
  obtain ⟨mB, τB, hτB, ⟨eB⟩⟩ := exists_mapData_isGenuineMetaplecticTensorProduct_of_shape_eq
    hn hA K H c D ε
    (show Δ.shape = (BlockShape.ofPair (Δ.terminal q hqm).degree (Δ.initial q hq).degree
        (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
        ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm))).flatten
        (blockPairFamily (T := BlockShape) (Δ.terminal q hqm).degree_pos
          (Δ.initial q hq).degree_pos
          ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm))
          (Δ.terminal q hqm).shape (Δ.initial q hq).shape) from
      (Δ.terminalSplitShape_flatten q hq hqm).symm) Δ.length_pos
    (Δ.terminalSplitShape_flatten_length_pos q hq hqm) Δ.factorsDown
    (fun k => Δ.terminalSplitFactorsDown q hq hqm (finSigmaFinEquiv.symm k).1
      (finSigmaFinEquiv.symm k).2)
    (Δ.terminalSplitFactorsDown_flatten_heq q hq hqm).symm mZ ω τZ hτZ
  have hquo0 : letI := (D (Δ.terminal q hqm).degree).topology;
      ZT.obj.IsQuotient ((kpNormalizedInduction
        ((K (Δ.terminal q hqm).degree).pointwiseMul (determinantTwist H c))
        (D (Δ.terminal q hqm).degree) hn ε (Δ.terminal q hqm).shape).obj τT).obj :=
    (letI := (D (Δ.terminal q hqm).degree).topology;
      SmoothRep.IsQuotient.of_isIrreducibleHead hheadT :)
  have hquo1 : letI := (D (Δ.initial q hq).degree).topology;
      ZI.obj.IsQuotient ((kpNormalizedInduction
        ((K (Δ.initial q hq).degree).pointwiseMul (determinantTwist H c))
        (D (Δ.initial q hq).degree) hn ε (Δ.initial q hq).shape).obj τI).obj :=
    (letI := (D (Δ.initial q hq).degree).topology;
      SmoothRep.IsQuotient.of_isIrreducibleHead hheadI :)
  have hIB := (hAs.pair (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
    ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm))
    (Δ.terminal q hqm).shape (Δ.initial q hq).shape
    (Δ.terminalSplitRefinement_length_pos q hq hqm)
    (Δ.terminalSplitFactorsDown q hq hqm) (Δ.terminalSplitFactorsDown_isIrreducible q hq hqm hb)
    ZT ZI hheadT.1 hheadI.1 mT mI ωT ωI τT τI hτT hτI m
    (Δ.terminalSplitShape_flatten_length_pos q hq hqm) mB ω τ τB hτ hτB).2 hquo0 hquo1
  have hIB' : letI := (D Δ.degree).topology;
      ((kpNormalizedInduction ((K Δ.degree).pointwiseMul (determinantTwist H c)) (D Δ.degree)
        hn ε (BlockShape.ofPair (Δ.terminal q hqm).degree (Δ.initial q hq).degree
        (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
        ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm)))).obj
          τ).obj.IsQuotient
      ((kpNormalizedInduction ((K Δ.degree).pointwiseMul (determinantTwist H c)) (D Δ.degree)
        hn ε Δ.shape).obj τZ).obj :=
    (letI := (D Δ.degree).topology;
      SmoothRep.IsQuotient.trans_iso hIB ((ObjectProperty.ι _).mapIso eB.symm) :)
  have hfin := kpNormalizedInduction_hasFiniteLength_of_tensor
    ((K Δ.degree).pointwiseMul (determinantTwist H c)) (D Δ.degree) hn ε Δ.shape
    (fun i => K (Δ.shape.size i)) H c mZ (fun i => D (Δ.shape.size i)) hA Δ.length_pos
    Δ.factorsDown ω τZ hτZ
    (fun i => KPSegment.member_quasicuspidal hn Δ hqc (Δ.length - 1 - (i : ℕ)))
  have : Nontrivial τ.obj := Classification.SegmentHeadSupport.nontrivial_of_isIrreducible hτ.1
  have : Nontrivial ((kpNormalizedInduction ((K Δ.degree).pointwiseMul (determinantTwist H c))
      (D Δ.degree) hn ε (BlockShape.ofPair (Δ.terminal q hqm).degree (Δ.initial q hq).degree
        (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
        ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm)))).obj
          τ).obj :=
    kpNormalizedInduction_nontrivial _ (D Δ.degree) hn ε
      (BlockShape.ofPair (Δ.terminal q hqm).degree (Δ.initial q hq).degree
        (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
        ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm)))
      Δ.degree_pos τ
  exact SmoothRep.isQuotient_of_isIrreducibleHead hheadZ hfin hIB'

/-- For `0 < q < b - a + 1`, a representation `L([a, b]_ρ)_ω` with the decreasing-product socle
property `IsKPSegmentReversedSocle` embeds in the normalized induction, along the ordered shape
`(deg [a + q, b]_ρ, deg [a, a + q - 1]_ρ)`, of any metaplectic tensor product for `ω` of
representations `L([a + q, b]_ρ)` and `L([a, a + q - 1]_ρ)` with the same property; the
embedding comes from induction in stages. -/
theorem KPSegment.isSubrepresentation_terminalSplit_of_isKPSegmentReversedSocle
    (hAs : KPProductAssociativityFor hn hA K H c D ε)
    (Δ : KPSegment.{u, u, u} (fun s => (K s).pointwiseMul (determinantTwist H c)) D ε)
    (hb : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (hqc : letI := (D Δ.rank).topology;
      IsKPQuasicuspidal ((K Δ.rank).pointwiseMul (determinantTwist H c)) (D Δ.rank) hn
        Δ.base.obj.representation)
    (q : ℕ) (hq : 0 < q) (hqm : q < Δ.length)
    (ω : Subgroup.center ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (ωT : Subgroup.center
      ((K (Δ.terminal q hqm).degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (ωI : Subgroup.center
      ((K (Δ.initial q hq).degree).pointwiseMul (determinantTwist H c)).Extension →* ℂˣ)
    (L : KPGenuineSmoothRep.{u, u} ((K Δ.degree).pointwiseMul (determinantTwist H c))
      (D Δ.degree).topology ε)
    (LT : KPGenuineSmoothRep.{u, u}
      ((K (Δ.terminal q hqm).degree).pointwiseMul (determinantTwist H c))
      (D (Δ.terminal q hqm).degree).topology ε)
    (LI : KPGenuineSmoothRep.{u, u}
      ((K (Δ.initial q hq).degree).pointwiseMul (determinantTwist H c))
      (D (Δ.initial q hq).degree).topology ε)
    (hL : IsKPSegmentReversedSocle hn hA K H c D ε Δ ω L)
    (hLT : IsKPSegmentReversedSocle hn hA K H c D ε (Δ.terminal q hqm) ωT LT)
    (hLI : IsKPSegmentReversedSocle hn hA K H c D ε (Δ.initial q hq) ωI LI)
    (m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.ofPair (Δ.terminal q hqm).degree (Δ.initial q hq).degree
        (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
        ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm)))
        (fun i => K ((BlockShape.ofPair (Δ.terminal q hqm).degree (Δ.initial q hq).degree
        (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
        ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm))).size i)) H c)
      ((K Δ.degree).pointwiseMul (determinantTwist H c)) (MonoidHom.id (rootsOfUnity n F))
      ((BlockShape.ofPair (Δ.terminal q hqm).degree (Δ.initial q hq).degree
        (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
        ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm))).leviEmbedding
        F))
    (τ : KPGenuineLeviSmoothRep.{u, u} ((K Δ.degree).pointwiseMul (determinantTwist H c))
      (D Δ.degree).topology ε (BlockShape.ofPair (Δ.terminal q hqm).degree
        (Δ.initial q hq).degree (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
        ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm))))
    (hτ : IsGenuineMetaplecticTensorProduct
      (BlockShape.ofPair (Δ.terminal q hqm).degree (Δ.initial q hq).degree
        (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
        ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm))) n
      ((K Δ.degree).pointwiseMul (determinantTwist H c)) hn (D Δ.degree) ε
      (fun i => K ((BlockShape.ofPair (Δ.terminal q hqm).degree (Δ.initial q hq).degree
        (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
        ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm))).size i)) H c
      m hA
      (fun i => D ((BlockShape.ofPair (Δ.terminal q hqm).degree (Δ.initial q hq).degree
        (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
        ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm))).size i))
      Nat.zero_lt_two
      (blockPairFamily (T := fun s => KPGenuineSmoothRep.{u, u}
          ((K s).pointwiseMul (determinantTwist H c)) (D s).topology ε)
        (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
        ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm)) LT LI) ω τ) :
    letI := (D Δ.degree).topology
    L.obj.IsSubrepresentation ((kpNormalizedInduction
      ((K Δ.degree).pointwiseMul (determinantTwist H c)) (D Δ.degree) hn ε
      (BlockShape.ofPair (Δ.terminal q hqm).degree (Δ.initial q hq).degree
        (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
        ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm)))).obj τ).obj := by
  let _ : TopologicalSpace ((K Δ.degree).pointwiseMul (determinantTwist H c)).Extension :=
    (D Δ.degree).topology
  obtain ⟨mL, τL, hτL, hsocL⟩ := hL
  obtain ⟨mT, τT, hτT, hsocT⟩ := hLT
  obtain ⟨mI, τI, hτI, hsocI⟩ := hLI
  obtain ⟨mB, τB, hτB, ⟨eB⟩⟩ := exists_mapData_isGenuineMetaplecticTensorProduct_of_shape_eq
    hn hA K H c D ε
    (show Δ.shape = (BlockShape.ofPair (Δ.terminal q hqm).degree (Δ.initial q hq).degree
        (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
        ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm))).flatten
        (blockPairFamily (T := BlockShape) (Δ.terminal q hqm).degree_pos
          (Δ.initial q hq).degree_pos
          ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm))
          (Δ.terminal q hqm).shape (Δ.initial q hq).shape) from
      (Δ.terminalSplitShape_flatten q hq hqm).symm) Δ.length_pos
    (Δ.terminalSplitShape_flatten_length_pos q hq hqm) Δ.factorsDown
    (fun k => Δ.terminalSplitFactorsDown q hq hqm (finSigmaFinEquiv.symm k).1
      (finSigmaFinEquiv.symm k).2)
    (Δ.terminalSplitFactorsDown_flatten_heq q hq hqm).symm mL ω τL hτL
  have hsub0 : letI := (D (Δ.terminal q hqm).degree).topology;
      LT.obj.IsSubrepresentation ((kpNormalizedInduction
        ((K (Δ.terminal q hqm).degree).pointwiseMul (determinantTwist H c))
        (D (Δ.terminal q hqm).degree) hn ε (Δ.terminal q hqm).shape).obj τT).obj :=
    (letI := (D (Δ.terminal q hqm).degree).topology;
      SmoothRep.IsSubrepresentation.of_isIrreducibleSocle hsocT :)
  have hsub1 : letI := (D (Δ.initial q hq).degree).topology;
      LI.obj.IsSubrepresentation ((kpNormalizedInduction
        ((K (Δ.initial q hq).degree).pointwiseMul (determinantTwist H c))
        (D (Δ.initial q hq).degree) hn ε (Δ.initial q hq).shape).obj τI).obj :=
    (letI := (D (Δ.initial q hq).degree).topology;
      SmoothRep.IsSubrepresentation.of_isIrreducibleSocle hsocI :)
  have hIB := (hAs.pair (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
    ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm))
    (Δ.terminal q hqm).shape (Δ.initial q hq).shape
    (Δ.terminalSplitRefinement_length_pos q hq hqm)
    (Δ.terminalSplitFactorsDown q hq hqm) (Δ.terminalSplitFactorsDown_isIrreducible q hq hqm hb)
    LT LI hsocT.1 hsocI.1 mT mI ωT ωI τT τI hτT hτI m
    (Δ.terminalSplitShape_flatten_length_pos q hq hqm) mB ω τ τB hτ hτB).1 hsub0 hsub1
  have hIB' : letI := (D Δ.degree).topology;
      ((kpNormalizedInduction ((K Δ.degree).pointwiseMul (determinantTwist H c)) (D Δ.degree)
        hn ε (BlockShape.ofPair (Δ.terminal q hqm).degree (Δ.initial q hq).degree
        (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
        ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm)))).obj
          τ).obj.IsSubrepresentation
      ((kpNormalizedInduction ((K Δ.degree).pointwiseMul (determinantTwist H c)) (D Δ.degree)
        hn ε Δ.shape).obj τL).obj :=
    (letI := (D Δ.degree).topology;
      SmoothRep.IsSubrepresentation.trans_iso hIB ((ObjectProperty.ι _).mapIso eB.symm) :)
  have hfin := kpNormalizedInduction_hasFiniteLength_of_tensor
    ((K Δ.degree).pointwiseMul (determinantTwist H c)) (D Δ.degree) hn ε Δ.shape
    (fun i => K (Δ.shape.size i)) H c mL (fun i => D (Δ.shape.size i)) hA Δ.length_pos
    Δ.factorsDown ω τL hτL
    (fun i => KPSegment.member_quasicuspidal hn Δ hqc (Δ.length - 1 - (i : ℕ)))
  have : Nontrivial τ.obj := Classification.SegmentHeadSupport.nontrivial_of_isIrreducible hτ.1
  have : Nontrivial ((kpNormalizedInduction ((K Δ.degree).pointwiseMul (determinantTwist H c))
      (D Δ.degree) hn ε (BlockShape.ofPair (Δ.terminal q hqm).degree (Δ.initial q hq).degree
        (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
        ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm)))).obj
          τ).obj :=
    kpNormalizedInduction_nontrivial _ (D Δ.degree) hn ε
      (BlockShape.ofPair (Δ.terminal q hqm).degree (Δ.initial q hq).degree
        (Δ.terminal q hqm).degree_pos (Δ.initial q hq).degree_pos
        ((Nat.add_comm _ _).trans (Δ.initial_degree_add_terminal_degree q hq hqm)))
      Δ.degree_pos τ
  exact SmoothRep.isSubrepresentation_of_isIrreducibleSocle hsocL hfin hIB'

end Embedding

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

local notation "K" => (fun s : ℕ => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
local notation "G" => (fun s : ℕ => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c))

include hH hψ in
/-- By Kaplan, Lapid and Zou, Proposition 7.2 (`KPSegmentSocleHeadStatement`), a
representation `Z(Δ)_ω` is also the irreducible cosocle of a decreasing product
`(ρ ν_ρ ^ b × ⋯ × ρ ν_ρ ^ a)_ω`. -/
theorem IsKPSegmentSocle.isKPSegmentReversedHead (hS : KPSegmentSocleHeadStatement.{u})
    (Δ : KPSegment.{u, u, u} G D ε)
    (hbase : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (hquasi : letI := (D Δ.rank).topology;
      IsKPQuasicuspidal (G Δ.rank) (D Δ.rank) hn Δ.base.obj.representation)
    (hexp : IsKPReducibilityExponent hn hA K H c D ε Δ.rank_pos Δ.base Δ.exponent)
    (ω : Subgroup.center (G Δ.degree).Extension →* ℂˣ)
    (Z : KPGenuineSmoothRep.{u, u} (G Δ.degree) (D Δ.degree).topology ε)
    (hZ : IsKPSegmentSocle hn hA K H c D ε Δ ω Z) :
    IsKPSegmentReversedHead hn hA K H c D ε Δ ω Z := by
  obtain ⟨m, τ, hτ, hsoc⟩ := hZ
  obtain ⟨τ', hτ'⟩ := IsGenuineMetaplecticTensorProduct.exists_segment_factorsDown n hn hA K H c
    D ε Δ m ω τ hτ
  obtain ⟨⟨Z', hZ', -, hZ'h⟩, -⟩ :=
    hS F n hζ hn hA H hH c hc ψ hψ D ε Δ hbase hquasi hexp m ω τ τ' hτ hτ'
  obtain ⟨j, hj, -⟩ := hZ'.2
  obtain ⟨e⟩ := hsoc.nonempty_equiv_of_subrepresentation hZ'.1 j hj
  exact ⟨m, τ', hτ', hZ'h.of_targetEquiv e⟩

include hH hψ in
/-- By Kaplan, Lapid and Zou, Proposition 7.2 (`KPSegmentSocleHeadStatement`), a
representation `L(Δ)_ω` is also the irreducible socle of a decreasing product
`(ρ ν_ρ ^ b × ⋯ × ρ ν_ρ ^ a)_ω`. -/
theorem IsKPSegmentHead.isKPSegmentReversedSocle (hS : KPSegmentSocleHeadStatement.{u})
    (Δ : KPSegment.{u, u, u} G D ε)
    (hbase : letI := (D Δ.rank).topology; Δ.base.obj.IsIrreducible)
    (hquasi : letI := (D Δ.rank).topology;
      IsKPQuasicuspidal (G Δ.rank) (D Δ.rank) hn Δ.base.obj.representation)
    (hexp : IsKPReducibilityExponent hn hA K H c D ε Δ.rank_pos Δ.base Δ.exponent)
    (ω : Subgroup.center (G Δ.degree).Extension →* ℂˣ)
    (L : KPGenuineSmoothRep.{u, u} (G Δ.degree) (D Δ.degree).topology ε)
    (hL : IsKPSegmentHead hn hA K H c D ε Δ ω L) :
    IsKPSegmentReversedSocle hn hA K H c D ε Δ ω L := by
  obtain ⟨m, τ, hτ, hhead⟩ := hL
  obtain ⟨τ', hτ'⟩ := IsGenuineMetaplecticTensorProduct.exists_segment_factorsDown n hn hA K H c
    D ε Δ m ω τ hτ
  obtain ⟨-, ⟨L', hL', -, hL's⟩⟩ :=
    hS F n hζ hn hA H hH c hc ψ hψ D ε Δ hbase hquasi hexp m ω τ τ' hτ hτ'
  obtain ⟨q, hq, -⟩ := hL'.2
  obtain ⟨e⟩ := hhead.nonempty_equiv_of_quotient hL'.1 q hq
  exact ⟨m, τ', hτ', hL's.of_targetEquiv e⟩

end Family

end Langlands.KazhdanPatterson
