import Langlands.Covering.KazhdanPatterson.KPSegmentSplitHead
import Langlands.Covering.KazhdanPatterson.KPSegmentLinkedSocleJuxtaposed
import Langlands.Covering.KazhdanPatterson.KPProductSocleTransfer

/-! # Irreducible heads of products of juxtaposed segments -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  {hn : (n : F) ≠ 0} {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ r, CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ r, LocalSplitData (projection ((K r).pointwiseMul (determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option hygiene false in
local notation "𝓡" s:max => KPGenuineSmoothRep.{u, u} (𝒢 s) (D s).topology ε

set_option hygiene false in
local notation "Char" s:max => Subgroup.center (𝒢 s).Extension →* ℂˣ

set_option hygiene false in
local notation "Seg" => KPCuspidalSegment.{u, u} hn hA K H c D ε

set_option maxHeartbeats 20000

omit [NeZero n] in
/-- The head of a cuspidal segment is the irreducible head of every product of the heads of its
initial and terminal pieces, in that order. -/
theorem KPProductAssociativityFor.isIrreducibleHead_initialSplit
    (hAs : KPProductAssociativityFor hn hA K H c D ε)
    (U : Seg) (q : ℕ) (hq : 0 < q) (hqm : q < U.val.length)
    {ω : Char U.val.degree}
    {ωI : Char (U.val.initial q hq).degree} {ωT : Char (U.val.terminal q hqm).degree}
    {L : 𝓡 U.val.degree} {LI : 𝓡 (U.val.initial q hq).degree}
    {LT : 𝓡 (U.val.terminal q hqm).degree}
    (hL : IsKPSegmentHead hn hA K H c D ε U.val ω L)
    (hLI : IsKPSegmentHead hn hA K H c D ε (U.val.initial q hq) ωI LI)
    (hLT : IsKPSegmentHead hn hA K H c D ε (U.val.terminal q hqm) ωT LT)
    {P : 𝓡 U.val.degree}
    (hP : IsKPPairProduct (hn := hn) (hA := hA) (U.val.initial q hq).degree_pos
      (U.val.terminal q hqm).degree_pos (U.val.initial_degree_add_terminal_degree q hq hqm)
      LI LT ω P) :
    letI := (D U.val.degree).topology
    Classification.IsIrreducibleHead P.obj.representation L.obj.representation := by
  let _ : TopologicalSpace (𝒢 U.val.degree).Extension := (D U.val.degree).topology
  obtain ⟨m, τ, hτ, ⟨e⟩⟩ := hP
  exact Classification.IsIrreducibleHead.of_equiv
    (SmoothRep.equivOfIso ((ObjectProperty.ι _).mapIso e))
    (U.val.isIrreducibleHead_initialSplit_of_isKPSegmentHead hAs U.property.1.1 U.property.1.2
      q hq hqm ω ωI ωT L LI LT hL hLI hLT m τ hτ)

omit [NeZero n] in
private theorem isIrreducibleHead_of_ndrec {N A B : ℕ} (hAN : A = N) (hAB : A = B)
    {P : 𝓡 N} {L : 𝓡 A}
    (h : letI := (D B).topology
      Classification.IsIrreducibleHead
        (Eq.ndrec (motive := fun s => 𝓡 s) (Eq.ndrec (motive := fun s => 𝓡 s) P hAN.symm)
          hAB).obj.representation
        (Eq.ndrec (motive := fun s => 𝓡 s) L hAB).obj.representation) :
    letI := (D N).topology
    Classification.IsIrreducibleHead P.obj.representation
      (Eq.ndrec (motive := fun s => 𝓡 s) L hAN).obj.representation := by
  subst hAN hAB
  exact h

/-- The initial-split head formula transports along weak equivalences of the cuspidal segments. -/
theorem KPProductAssociativityFor.isIrreducibleHead_of_weaklyEquivalent_split
    (hAs : KPProductAssociativityFor hn hA K H c D ε)
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    (U₀ : Seg) (q : ℕ) (hq : 0 < q) (hqm : q < U₀.val.length)
    {Δ₁ Δ₂ U : Seg}
    (w₁ : Δ₁.IsWeaklyEquivalent (U₀.initial q hq))
    (w₂ : Δ₂.IsWeaklyEquivalent (U₀.terminal q hqm)) (wU : U.IsWeaklyEquivalent U₀)
    {ω₁ : Char Δ₁.val.degree} {ω₂ : Char Δ₂.val.degree}
    {L₁ : 𝓡 Δ₁.val.degree} {L₂ : 𝓡 Δ₂.val.degree}
    (hL₁ : IsKPSegmentHead hn hA K H c D ε Δ₁.val ω₁ L₁)
    (hL₂ : IsKPSegmentHead hn hA K H c D ε Δ₂.val ω₂ L₂) {N : ℕ}
    (h : Δ₁.val.degree + Δ₂.val.degree = N)
    {ω : Char N} {P : 𝓡 N}
    (hP : IsKPPairProduct (hn := hn) (hA := hA) Δ₁.val.degree_pos Δ₂.val.degree_pos h L₁ L₂ ω P)
    (hUN : U.val.degree = N) {LU : 𝓡 U.val.degree}
    (hLU : IsKPSegmentHead hn hA K H c D ε U.val
      (Eq.ndrec (motive := fun s => Char s) ω hUN.symm) LU) :
    letI := (D N).topology
    Classification.IsIrreducibleHead P.obj.representation
      (Eq.ndrec (motive := fun s => 𝓡 s) LU hUN).obj.representation := by
  have hLI := (w₁.constituents hUnique ω₁ L₁).2 hL₁
  have hLT := (w₂.constituents hUnique ω₂ L₂).2 hL₂
  have hL₀ := (wU.constituents hUnique _ LU).2 hLU
  have hP' := IsKPInducedProduct.pair_transport (U₀.val.initial q hq).degree_pos
    (U₀.val.terminal q hqm).degree_pos (U₀.val.initial_degree_add_terminal_degree q hq hqm)
    w₁.degree_eq w₂.degree_eq hUN.symm wU.degree_eq hP
  have hhead := hAs.isIrreducibleHead_initialSplit U₀ q hq hqm hL₀ hLI hLT hP'
  exact isIrreducibleHead_of_ndrec hUN wU.degree_eq hhead

variable (hn hA K H c D ε) in
/-- The juxtaposed case of Kaplan, Lapid, and Zou, Proposition 7.4 for `L`. If `Δ₁` is weakly
equivalent to `δ₁` and `δ₁` precedes `Δ₂` with disjoint support, the product `L(Δ₁) × L(Δ₂)` has
irreducible head `L(U)`, where `U` has the union support. The central character on `U` is the
product character transported along `deg U = deg Δ₁ + deg Δ₂`. -/
def KPJuxtaposedSegmentHeadFor : Prop :=
  ∀ {Δ₁ Δ₂ : Seg}
    {ω₁ : Char Δ₁.val.degree} {ω₂ : Char Δ₂.val.degree}
    {L₁ : 𝓡 Δ₁.val.degree} {L₂ : 𝓡 Δ₂.val.degree},
    IsKPSegmentHead hn hA K H c D ε Δ₁.val ω₁ L₁ →
    IsKPSegmentHead hn hA K H c D ε Δ₂.val ω₂ L₂ →
    ∀ {ω : Char (Δ₁.val.degree + Δ₂.val.degree)} {P : 𝓡 (Δ₁.val.degree + Δ₂.val.degree)},
    IsKPPairProduct (hn := hn) (hA := hA) Δ₁.val.degree_pos Δ₂.val.degree_pos rfl L₁ L₂ ω P →
    ∀ {δ₁ : Seg}, Δ₁.IsWeaklyEquivalent δ₁ → δ₁.Precedes Δ₂ →
    ∀ {U : Seg},
    U.val.support = δ₁.val.support ∪ Δ₂.val.support →
    δ₁.val.support ∩ Δ₂.val.support = ∅ →
    ∃ h : U.val.degree = Δ₁.val.degree + Δ₂.val.degree,
      ∀ LU : 𝓡 U.val.degree,
        IsKPSegmentHead hn hA K H c D ε U.val (Eq.ndrec (motive := fun s => Char s) ω h.symm) LU →
        letI := (D (Δ₁.val.degree + Δ₂.val.degree)).topology
        Classification.IsIrreducibleHead P.obj.representation
          (Eq.ndrec (motive := fun s => 𝓡 s) LU h).obj.representation

/-- The split of the union into consecutive intervals proves the juxtaposed cosocle formula. -/
theorem KPProductCalculus.isIrreducibleHead_of_precedes_of_inter_eq_empty
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε) :
    KPJuxtaposedSegmentHeadFor hn hA K H c D ε := by
  intro Δ₁ Δ₂ ω₁ ω₂ L₁ L₂ hL₁ hL₂ ω P hP δ₁ hw hpre U hU hJ
  have hdeg := KPCuspidalSegment.degree_union_of_inter_eq_empty hw hU hJ
  refine ⟨hdeg, fun LU hLU => ?_⟩
  have hs := hpre.exists_juxtaposed_split hJ
  let U₀ := hs.choose
  let q := hs.choose_spec.choose
  have hq : 0 < q := hs.choose_spec.choose_spec.choose
  have hqm : q < U₀.val.length := hs.choose_spec.choose_spec.choose_spec.choose
  have hsplit := hs.choose_spec.choose_spec.choose_spec.choose_spec
  have w₁ : Δ₁.IsWeaklyEquivalent (U₀.initial q hq) := hw.of_support_eq_right hsplit.1.symm
  have w₂ : Δ₂.IsWeaklyEquivalent (U₀.terminal q hqm) :=
    KPCuspidalSegment.isWeaklyEquivalent_of_support_eq hsplit.2.1.symm
  have wU : U.IsWeaklyEquivalent U₀ :=
    KPCuspidalSegment.isWeaklyEquivalent_of_support_eq (hU.trans hsplit.2.2.symm)
  exact hcalc.assoc.isIrreducibleHead_of_weaklyEquivalent_split hUnique U₀ q hq hqm
    w₁ w₂ wU hL₁ hL₂ rfl hP hdeg hLU

end Langlands.KazhdanPatterson
