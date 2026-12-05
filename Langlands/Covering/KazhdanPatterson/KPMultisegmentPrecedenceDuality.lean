import Langlands.Covering.KazhdanPatterson.KPMultisegmentDualOrdering
import Langlands.Covering.KazhdanPatterson.KPSegmentPrecedenceDuality

/-! # Permitted orders of genuine contragredient multisegments -/

noncomputable section

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1}
  {K : ∀ s, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F)}
  {H : Fˣ →* Fˣ →* rootsOfUnity n F} {c : ℤ}
  {D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (_root_.Langlands.KazhdanPatterson.determinantTwist H c)))}
  {ε ε' : FaithfulCoefficientCharacter (rootsOfUnity n F)}


private def castCoefficient (h : ε = ε') (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) : KPCuspidalSegment.{u, u} hn hA K H c D ε' := h ▸ Δ

private theorem castCoefficient_support (h : ε = ε') (Δ : KPCuspidalSegment.{u, u} hn hA K H c D ε) :
    (castCoefficient h Δ).val.support = Δ.val.support := by
  subst ε'
  rfl

private theorem castCoefficient_weaklyPrecedes (h : ε = ε') {Δ Ξ : KPCuspidalSegment.{u, u} hn hA K H c D ε}
    (hprec : Δ.WeaklyPrecedes Ξ) : (castCoefficient h Δ).WeaklyPrecedes (castCoefficient h Ξ) := by
  subst ε'
  exact hprec

/-- Weak precedence between smooth dual segments reverses to weak precedence
between the original segments when the dual steps are unique. -/
theorem KPCuspidalSegment.weaklyPrecedes_of_contragredient
    (hunique : KPReducibilityExponentUnique hn hA K H c D ε.inverse)
    {Δ Ξ : KPCuspidalSegment.{u, u} hn hA K H c D ε} (h : Δ.contragredient.WeaklyPrecedes Ξ.contragredient) :
    Ξ.WeaklyPrecedes Δ := by
  have hε : ε.inverse.inverse = ε := Subtype.ext (inv_inv ε.val)
  have h' := castCoefficient_weaklyPrecedes hε (h.contragredient hunique)
  exact h'.of_support_eq ((castCoefficient_support hε _).trans Ξ.support_bidual)
    ((castCoefficient_support hε _).trans Δ.support_bidual)

/-- Reversing the pointwise dual segments of a permitted enumeration gives a
permitted enumeration, provided the dual steps are unique. -/
theorem KPMultisegmentOrdering.IsPrecedenceOrdered.contragredientReverse {r : ℕ}
    {d : KPMultisegmentOrdering.{u, u} hn hA K H c D ε r}
    (h : d.IsPrecedenceOrdered) (hunique : KPReducibilityExponentUnique hn hA K H c D ε.inverse) :
    d.contragredientReverse.IsPrecedenceOrdered := by
  intro i j hij hp
  apply h j.rev i.rev (Fin.rev_lt_rev.mpr hij)
  exact KPCuspidalSegment.weaklyPrecedes_of_contragredient hunique hp

end Langlands.KazhdanPatterson
