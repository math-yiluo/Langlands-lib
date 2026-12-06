import Langlands.Covering.KazhdanPatterson.KPSegmentPrecedenceDuality
import Langlands.Covering.KazhdanPatterson.KPMultisegmentWeakLabels

/-! # Orientation of weakly linked genuine cuspidal segments -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open NormalizedTwoCocycle.Extension (inl projection projection_inl)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData
    (projection ((K s).pointwiseMul (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}

variable (hn hA K H c D ε) in
/-- The proposition that any two weakly linked genuine cuspidal segments are in weak precedence
order in one of the two directions. -/
def KPWeakLinkOrientation : Prop :=
  ∀ Δ Γ : KPCuspidalSegment.{u, u} hn hA K H c D ε,
    Δ.IsWeaklyLinked Γ → Δ.WeaklyPrecedes Γ ∨ Γ.WeaklyPrecedes Δ

namespace KPCuspidalSegment

/-- Weak equivalence of cuspidal segments is symmetric when the positive reducibility exponent
of an irreducible base is unique. -/
theorem IsWeaklyEquivalent.symm_of_unique [NeZero n]
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    {Δ Γ : KPCuspidalSegment.{u, u} hn hA K H c D ε} (h : Δ.IsWeaklyEquivalent Γ) :
    Γ.IsWeaklyEquivalent Δ := by
  have hExp := hUnique.exponent_eq_of_isBaseWeaklyEquivalent
  exact (weakLabel_eq_iff hExp Γ Δ).mp ((weakLabel_eq_iff hExp Δ Γ).mpr h).symm

/-- Weakly linked cuspidal segments are in weak precedence order in one of the two directions,
when the positive reducibility exponent of an irreducible base is unique. -/
theorem IsWeaklyLinked.weaklyPrecedes_or_weaklyPrecedes [NeZero n]
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε)
    {Δ Γ : KPCuspidalSegment.{u, u} hn hA K H c D ε} (h : Δ.IsWeaklyLinked Γ) :
    Δ.WeaklyPrecedes Γ ∨ Γ.WeaklyPrecedes Δ := by
  obtain ⟨δ, hΔδ, hlink⟩ := h
  rcases hlink.precedes_or_precedes hUnique with hp | hp
  · exact Or.inl ⟨δ, hΔδ, hp⟩
  · right
    obtain ⟨χ, hχ, hs⟩ := (hΔδ.symm_of_unique hUnique).exists_determinantTwist_support hUnique
    refine ⟨Γ.determinantTwist _ _ _ _ _ _ χ hχ hA,
      isWeaklyEquivalent_of_determinantTwist_support hχ
        (Γ.val.support_determinantTwist _ _ _ _ _ _ χ hχ), ?_⟩
    exact (hp.determinantTwist hχ).of_support_eq rfl
      ((δ.val.support_determinantTwist _ _ _ _ _ _ χ hχ).trans hs.symm)

end KPCuspidalSegment

/-- When the positive reducibility exponent of an irreducible base is unique, any two weakly
linked genuine cuspidal segments are in weak precedence order in one of the two directions. -/
theorem kpWeakLinkOrientation_of_unique [NeZero n]
    (hUnique : KPReducibilityExponentUnique hn hA K H c D ε) :
    KPWeakLinkOrientation hn hA K H c D ε :=
  fun _ _ h => h.weaklyPrecedes_or_weaklyPrecedes hUnique

end Langlands.KazhdanPatterson
