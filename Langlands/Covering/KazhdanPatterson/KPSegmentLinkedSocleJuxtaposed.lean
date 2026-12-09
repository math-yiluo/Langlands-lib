import Langlands.Covering.KazhdanPatterson.KPSegmentLinkedSocle
import Langlands.Covering.KazhdanPatterson.KPMultisegmentDualOrdering

/-! # Socles of products of juxtaposed segments: the presentation -/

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
/-- A cuspidal segment is the interval of itself beginning at its start with its length. -/
theorem KPCuspidalSegment.interval_self (E : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    E.interval E.val.start E.val.length E.val.length_pos = E := rfl

/-- If `δ₁` precedes `Δ₂` and their supports are disjoint, they have presentations on a common
line in which the interval for `Δ₂` starts immediately after the interval for `δ₁`. -/
theorem KPCuspidalSegment.Precedes.exists_juxtaposed_presentation
    {δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε} (hpre : δ₁.Precedes Δ₂)
    (hJ : δ₁.val.support ∩ Δ₂.val.support = ∅) :
    ∃ (E : KPCuspidalSegment.{u, u} hn hA K H c D ε) (ℓ₂ : ℕ) (hℓ₂ : 0 < ℓ₂),
      E.val.support = δ₁.val.support ∧
      (E.interval (E.val.start + (E.val.length : ℤ)) ℓ₂ hℓ₂).val.support = Δ₂.val.support := by
  obtain ⟨-, E, a₂, ℓ₂, hℓ₂, hE, hE₂, hs, he, hgap⟩ := hpre
  have hinter : (E.interval E.val.start E.val.length E.val.length_pos).val.support ∩
      (E.interval a₂ ℓ₂ hℓ₂).val.support = ∅ := by
    rw [KPCuspidalSegment.interval_self, hE, hE₂]
    exact hJ
  rw [KPCuspidalSegment.interval_support_inter E E.val.length_pos hℓ₂ hs.le he.le] at hinter
  have ha₂ : a₂ = E.val.start + (E.val.length : ℤ) := by
    by_contra hne
    have hmem : E.lineClass a₂ ∈
        E.lineClass '' Set.Ico a₂ (E.val.start + (E.val.length : ℤ)) :=
      ⟨a₂, ⟨le_rfl, lt_of_le_of_ne hgap hne⟩, rfl⟩
    rw [hinter] at hmem
    exact hmem
  subst a₂
  exact ⟨E, ℓ₂, hℓ₂, hE, hE₂⟩

set_option maxHeartbeats 20000 in
/-- Two juxtaposed cuspidal segments are the initial and terminal pieces of a common
interval up to equality of support. The common interval has their union as support. -/
theorem KPCuspidalSegment.Precedes.exists_juxtaposed_split
    {δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε} (hpre : δ₁.Precedes Δ₂)
    (hJ : δ₁.val.support ∩ Δ₂.val.support = ∅) :
    ∃ (U₀ : KPCuspidalSegment.{u, u} hn hA K H c D ε) (q : ℕ) (hq : 0 < q)
      (hqm : q < U₀.val.length),
      (U₀.initial q hq).val.support = δ₁.val.support ∧
      (U₀.terminal q hqm).val.support = Δ₂.val.support ∧
      U₀.val.support = δ₁.val.support ∪ Δ₂.val.support := by
  have hp := KPCuspidalSegment.Precedes.exists_juxtaposed_presentation
    (hn := hn) (hA := hA) (K := K) (H := H) (c := c) (D := D) (ε := ε)
    (δ₁ := δ₁) (Δ₂ := Δ₂) hpre hJ
  let E := hp.choose
  let ℓ₂ := hp.choose_spec.choose
  have hℓ₂ : 0 < ℓ₂ := hp.choose_spec.choose_spec.choose
  have hE : E.val.support = δ₁.val.support := hp.choose_spec.choose_spec.choose_spec.1
  have hE₂ : (E.interval (E.val.start + (E.val.length : ℤ)) ℓ₂ hℓ₂).val.support =
      Δ₂.val.support := hp.choose_spec.choose_spec.choose_spec.2
  have hL : 0 < E.val.length + ℓ₂ := by omega
  have hqm : E.val.length < E.val.length + ℓ₂ := by omega
  let U₀ := E.interval E.val.start (E.val.length + ℓ₂) hL
  let b := E.val.start + (E.val.length : ℤ)
  have hΔ₂ : Δ₂.val.support = E.lineClass '' Set.Ico b (b + (ℓ₂ : ℤ)) :=
    hE₂.symm.trans (KPCuspidalSegment.interval_support_eq_image_Ico E b ℓ₂ hℓ₂)
  have hT : (U₀.terminal E.val.length hqm).val.support = Δ₂.val.support := by
    have hlen : E.val.length + ℓ₂ - E.val.length = ℓ₂ := Nat.add_sub_cancel_left _ _
    exact (KPCuspidalSegment.interval_support_eq_image_Ico E b _ (Nat.sub_pos_of_lt hqm)).trans
      ((congrArg (fun k : ℕ => E.lineClass '' Set.Ico b (b + (k : ℤ))) hlen).trans hΔ₂.symm)
  have hEs : E.val.support =
      E.lineClass '' Set.Ico E.val.start (E.val.start + (E.val.length : ℤ)) :=
    KPCuspidalSegment.interval_support_eq_image_Ico E _ _ E.val.length_pos
  have hico : Set.Ico E.val.start b ∪ Set.Ico b (b + (ℓ₂ : ℤ)) =
      Set.Ico E.val.start (E.val.start + ((E.val.length + ℓ₂ : ℕ) : ℤ)) := by
    ext x
    simp only [Set.mem_union, Set.mem_Ico]
    dsimp only [b]
    push_cast
    omega
  have hU₀ : U₀.val.support = δ₁.val.support ∪ Δ₂.val.support := by
    calc
      U₀.val.support = E.lineClass '' Set.Ico E.val.start
          (E.val.start + ((E.val.length + ℓ₂ : ℕ) : ℤ)) :=
        KPCuspidalSegment.interval_support_eq_image_Ico E _ _ hL
      _ = E.lineClass '' (Set.Ico E.val.start b ∪ Set.Ico b (b + (ℓ₂ : ℤ))) :=
        congrArg (Set.image E.lineClass) hico.symm
      _ = E.lineClass '' Set.Ico E.val.start b ∪ E.lineClass '' Set.Ico b (b + (ℓ₂ : ℤ)) :=
        Set.image_union _ _ _
      _ = δ₁.val.support ∪ Δ₂.val.support :=
        congrArg₂ Set.union (hEs.symm.trans hE) hΔ₂.symm
  exact ⟨U₀, E.val.length, E.val.length_pos, hqm, hE, hT, hU₀⟩

set_option maxHeartbeats 20000 in
/-- Juxtaposed segments (Kaplan, Lapid and Zou, Proposition 7.4, the case of an empty
intersection). Let `Δ₁` be weakly equivalent to `δ₁`, let `δ₁` precede `Δ₂` with
`δ₁ ∩ Δ₂ = ∅`, and let `U` be a cuspidal segment with support `δ₁ ∪ Δ₂`. Then
`deg U = deg Δ₁ + deg Δ₂`, and every representation `Z(U)` at the character `ω` (transported to
`deg U`) is the irreducible socle of every product `(Z(Δ₁) × Z(Δ₂))_ω`. -/
theorem KPProductCalculus.isIrreducibleSocle_of_precedes_of_inter_eq_empty
    (hcalc : KPProductCalculus hn hA K H c D ε)
    (hcrit : KPJacquetInductionSupportCriterionFor hn hA K H c D ε)
    (hfac : KPTensorFactorsFor hn hA K H c D ε)
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    {Δ₁ Δ₂ : KPCuspidalSegment.{u, u} hn hA K H c D ε}
    {ω₁ : Subgroup.center (𝒢 Δ₁.val.degree).Extension →* ℂˣ}
    {ω₂ : Subgroup.center (𝒢 Δ₂.val.degree).Extension →* ℂˣ}
    {Z₁ : 𝓡 Δ₁.val.degree} {Z₂ : 𝓡 Δ₂.val.degree}
    (hZ₁ : IsKPSegmentSocle hn hA K H c D ε Δ₁.val ω₁ Z₁)
    (hZ₂ : IsKPSegmentSocle hn hA K H c D ε Δ₂.val ω₂ Z₂)
    {ω : Subgroup.center (𝒢 (Δ₁.val.degree + Δ₂.val.degree)).Extension →* ℂˣ}
    {P : 𝓡 (Δ₁.val.degree + Δ₂.val.degree)}
    (hP : IsKPInducedProduct hn hA K H c D ε
      (BlockShape.ofPair _ _ Δ₁.val.degree_pos Δ₂.val.degree_pos rfl) Nat.zero_lt_two
      (blockPairFamily (T := fun s => 𝓡 s) Δ₁.val.degree_pos Δ₂.val.degree_pos rfl Z₁ Z₂) ω P)
    {δ₁ : KPCuspidalSegment.{u, u} hn hA K H c D ε} (hw : Δ₁.IsWeaklyEquivalent δ₁)
    (hpre : δ₁.Precedes Δ₂) {U : KPCuspidalSegment.{u, u} hn hA K H c D ε}
    (hU : U.val.support = δ₁.val.support ∪ Δ₂.val.support)
    (hJ : δ₁.val.support ∩ Δ₂.val.support = ∅) :
    ∃ h : U.val.degree = Δ₁.val.degree + Δ₂.val.degree,
      ∀ ZU : 𝓡 U.val.degree,
        IsKPSegmentSocle hn hA K H c D ε U.val
          (Eq.ndrec (motive := fun s => Subgroup.center (𝒢 s).Extension →* ℂˣ) ω h.symm) ZU →
        letI := (D (Δ₁.val.degree + Δ₂.val.degree)).topology
        Classification.IsIrreducibleSocle P.obj.representation
          (Eq.ndrec (motive := fun s => 𝓡 s) ZU h).obj.representation := by
  have hdeg := KPCuspidalSegment.degree_union_of_inter_eq_empty hw hU hJ
  refine ⟨hdeg, fun ZU hZU => ?_⟩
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
  exact hcalc.isIrreducibleSocle_of_weaklyEquivalent_split
    (N := Δ₁.val.degree + Δ₂.val.degree) hcrit hfac hUnique U₀ q hq hqm
    w₁ w₂ wU hZ₁ hZ₂ rfl hP hdeg hZU

end Calculus

end Langlands.KazhdanPatterson
