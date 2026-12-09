import Langlands.Representation.RealReductive.ZeroGroupCentre
import Langlands.Representation.RealReductive.ZeroGroupRestriction
import Langlands.Representation.RealReductive.ZeroGroupTestFunction

/-!
# Proof of `CompactCentreTraceTransferStatement`

For a linear real reductive group `R` of inner type, `R₀ = R.zeroReductive hR` and a continuous
character `χ` of `A_G = R.splitComponent`, the four clauses of
`CompactCentreTraceTransferStatement` are assembled from the following results:

* (o) `zeroReductive_isInnerType` and `zeroReductive_splitComponent`
  (`ZeroReductiveInnerType`), `zeroGroup_zeroReductive` (`ZeroReductiveProjection`) and
  `isCompact_center_zeroGroup` (`ZeroGroupCentre`);
* (a) and (b) `extendRepresentation`, `isEquivalent_iff_restrict`,
  `isIrreducible_iff_restrict`, `isAdmissible_iff_restrict` and `isUnitary_iff_restrict`
  (`ZeroGroupRestriction`);
* (c) `restrict_mem_testFunction`, `existsUnique_restrict_eq` and `hasTraceOn_restrict_iff`
  (`ZeroGroupTestFunction`).
-/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- **Passage from `G` to `⁰G` for groups of inner type**: the restriction theorem
`CompactCentreTraceTransferStatement`, derived from the product decomposition `G = ⁰G × A_G`
(Wallach 1988, 2.2.2, printed p. 48; Borel–Wallach 2000, 0.3.2, printed p. 5). -/
theorem compactCentreTraceTransfer : CompactCentreTraceTransferStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R hR χ hχ
  refine ⟨⟨R.zeroReductive_isInnerType hR, R.zeroReductive_splitComponent hR,
      R.zeroGroup_zeroReductive hR, R.isCompact_center_zeroGroup hR⟩,
    ⟨fun σ => ⟨R.extendRepresentation hR χ hχ σ,
        R.extendRepresentation_action_splitComponent hR χ hχ σ,
        R.isEquivalent_restrict_extendRepresentation hR χ hχ σ⟩,
      fun π π' hπ hπ' => R.isEquivalent_iff_restrict hR χ π π' hπ hπ'⟩,
    fun π hπ => ⟨R.isIrreducible_iff_restrict hR χ π hπ, R.isAdmissible_iff_restrict hR π,
      fun h => by have := h; exact R.isUnitary_iff_restrict hR χ π hπ⟩,
    fun f => R.restrict_mem_testFunction hR χ f.2,
    fun φ => R.existsUnique_restrict_eq hR χ hχ φ, ?_⟩
  intro π _ _ _ _ _ μ μ₀ hμ f c
  subst hμ
  exact R.hasTraceOn_restrict_iff hR π μ₀ f.val c

end Langlands.RealReductive
