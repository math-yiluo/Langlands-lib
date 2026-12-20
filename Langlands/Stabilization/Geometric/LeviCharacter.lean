import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! # The product character in global Levi vanishing -/

set_option autoImplicit false

universe u v

namespace Langlands.Stabilization.Geometric

/-- The quotient of the intersection of fixed centres by the common central subgroup. -/
abbrev LeviCharacterQuotient {H : Type u} [CommGroup H] {ι : Type v}
    (C : ι → Subgroup H) (D : Subgroup H) :=
  (⨅ i, C i : Subgroup H) ⧸ D.subgroupOf (⨅ i, C i)

/-- The subgroup calculation in Arthur's Lemma 9.3. The separation hypothesis
allows the coset of each `z i` modulo `A i` to be attained simultaneously.
The product of the characters then descends to a nontrivial character, with
zero sum for any function transforming by it on the finite quotient. -/
def LeviCharacterStatement (H : Type u) [CommGroup H] (ι : Type v) [Fintype ι]
    (C A : ι → Subgroup H) (D Z : Subgroup H)
    (hD : D ≤ ⨅ i, C i) (hZ : Z ≤ D) (hA : ∀ i, A i ≤ C i)
    (_hsep : ∀ i, Z ≤ A i ⊔ ⨅ j, ⨅ (_ : j ≠ i), A j)
    (χ : ∀ i, C i →* ℂˣ)
    (_hker : ∀ i (a : A i), χ i ⟨a.val, hA i a.property⟩ = 1)
    (_hglobal : ∀ d : D,
      ∏ i, χ i ⟨d.val, (hD.trans (iInf_le C i)) d.property⟩ = 1)
    (_hlocal : ∃ i, ∃ z : Z,
      χ i ⟨z.val, (hZ.trans (hD.trans (iInf_le C i))) z.property⟩ ≠ 1) : Prop :=
  (∀ z : ι → Z, ∃ x : ↥(⨅ i, C i : Subgroup H), ∀ i, x.val * (z i).val⁻¹ ∈ A i) ∧
    ∃ ψ : LeviCharacterQuotient C D →* ℂˣ, ψ ≠ 1 ∧
      (∀ x : ↥(⨅ i, C i : Subgroup H),
        ψ (QuotientGroup.mk x) = ∏ i, χ i ⟨x.val, (iInf_le C i) x.property⟩) ∧
      ∀ [Fintype (LeviCharacterQuotient C D)] (f : LeviCharacterQuotient C D → ℂ),
        (∀ s, f s = (ψ s : ℂ) * f 1) → ∑ s, f s = 0

end Langlands.Stabilization.Geometric
