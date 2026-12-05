import Langlands.Covering.KazhdanPatterson.KPFiniteBlockComparisons
import Langlands.Covering.KazhdanPatterson.KPOppositeInductionReversal
import Langlands.Covering.KazhdanPatterson.KPProductIrreducibilityCriterionProof
import Langlands.Covering.KazhdanPatterson.KPTensorUniqueness

/-! # Products in the reversed order for Kazhdan–Patterson covers

Conjugation by a lift of the block reversal matrix carries a metaplectic tensor product of
`(πₖ, …, π₁)` on the covered Levi of the reversed shape to a metaplectic tensor product of
`(π₁, …, πₖ)` on the covered Levi of the original shape, for the same central character
(`isGenuineMetaplecticTensorProduct_reverseConjugate`). Uniqueness of metaplectic tensor
products then identifies it with `τ`, and the reversal of induction from the opposite parabolic
(`kpOppositeInductionReversal`) gives the isomorphism of the two products. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open Aubert.General (conjugationEquiv conjugationFunctor)
open NormalizedTwoCocycle.Extension (projection sectionMap)

attribute [local instance] trivialCoefficientAction

universe u

/-- Kaplan, Lapid and Zou, Proposition 5.2(3), for the Kazhdan–Patterson covers: a metaplectic
tensor product `τ` of `(π₁, …, πₖ)` is isomorphic to the conjugate `x ↦ τ'(g⁻¹ x g)` of a
metaplectic tensor product `τ'` of `(πₖ, …, π₁)` on the covered Levi of the reversed shape with
the same central character, and the normalized induction of `τ'` along the standard parabolic of
the reversed shape is isomorphic to the normalized induction of `τ` along the opposite
parabolic. -/
theorem kpReversedProduct : KPReversedProductStatement.{u} := by
  intro F _ _ _ _ n _ hζ hn hA H hH c hc ψ hψ K G D ε r B hB π hπ m m' ω τ τ' hτ hτ'
  let : TopologicalSpace (G r).Extension := (D r).topology
  let : IsTopologicalGroup (G r).Extension := (D r).isTopologicalGroup
  have hconj : ∀ g : (G r).Extension, projection (G r) g = B.reverseMatrix F →
      ∀ hgM : ∀ x : (G r).Extension, x ∈ (kpOppositeParabolicTriple (G r) (D r) hn B).M ↔
          g⁻¹ * x * g ∈ (kpParabolicTriple (G r) (D r) hn B.reverse).M,
        Nonempty (τ.obj ≅ (conjugationFunctor g hgM).obj τ'.obj) := by
    intro g hg hgM
    have hT := isGenuineMetaplecticTensorProduct_reverseConjugate B n (G r) hn (D r) ε
      (fun i => K (B.size i)) H c m m' hA (fun i => D (B.size i)) hB π ω hg hgM τ' hτ'
    obtain ⟨e⟩ := nonempty_iso_of_isGenuineMetaplecticTensorProduct B n (G r) hn (D r) ε
      (fun i => K (B.size i)) H c m hA (fun i => D (B.size i)) hB π
      (hB.trans_le B.length_le) (kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ r)
      (fun i => kpHilbertFamily_diag hζ H hH hn hA c hc ψ hψ (B.size i))
      (kpHilbertPairing_skew hζ H hH) (kpHilbertPairing_radical hζ H hH) hπ ω τ _ hτ hT
    exact ⟨(ObjectProperty.ι _).mapIso e⟩
  refine ⟨hconj, ?_⟩
  let g := sectionMap (G r) (B.reverseMatrix F)
  have hg : projection (G r) g = B.reverseMatrix F := rfl
  have hgM (x : (G r).Extension) :
      x ∈ (kpOppositeParabolicTriple (G r) (D r) hn B).M ↔
        g⁻¹ * x * g ∈ (kpParabolicTriple (G r) (D r) hn B.reverse).M := by
    change x ∈ leviPreimage B (G r) ↔ g⁻¹ * x * g ∈ leviPreimage B.reverse (G r)
    rw [kpReverseLevi_mem_iff B (G r) g hg (g⁻¹ * x * g)]
    have hx : g * (g⁻¹ * x * g) * g⁻¹ = x := by group
    rw [hx]
  exact kpOppositeInductionReversal F r n (G r) (D r) hn ε B g hg hgM τ τ' (hconj g hg hgM)

end Langlands.KazhdanPatterson
