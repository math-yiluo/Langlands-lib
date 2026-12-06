# The order of a transform, through the completion

Module `Hironaka.Algebra.Local.TransformOrder`, a copy of the file of the same path of the Lean library resolutionorg/hironaka. The origin of the file and what the copy changes are given at the end of this page.

Let R be a regular local ℚ-algebra with regular parameters x, and P = (x₀, …, xᵣ). For a local map φ : R → B with B Noetherian local, `ordElem_le_of_completionMap_eq_subst` assumes an isomorphism Ψ : κ(R)⟦Y⟧ ≃ B̂ identifying the completed map, under the source Cohen isomorphism, with the chart substitution Xᵢ ↦ YᵣYᵢ for i < r and Xᵢ ↦ Yᵢ otherwise. If f ∈ Pᵐ, ord(f) = m and φ(xᵣ)ᵐ g = φ(f), then ord_B(g) ≤ m.

In the source series, the degree in the center variables is at least m throughout the support. After substitution and division by Yᵣᵐ, a monomial of total source degree m survives with total degree at most m. The completed target is a domain, so the pivot power cancels, identifying the resulting series with g. Completion and the isomorphism preserve order.

The ideal version `ord_map_transformIdeal_le_of_forall` assumes I ⊆ Pᵐ, ord(I) = m and the element bound for transforms of its order-m elements under a map from the chart ring to a local ring. An element of I of order m, which exists in a Noetherian local ring (`exists_mem_ordElem_eq_of_ord_eq`: the order of a finitely generated ideal is attained on a generator), then gives the transformed ideal's order bound. The completed-map identification is a hypothesis of the element theorem, not established here. The file also proves that the order of an ideal is invariant under isomorphisms of local rings (`ord_map_ringEquiv`).

## Origin of the file

Copied from the Lean library hironaka (https://github.com/resolutionorg/hironaka), commit `044d89c9455859446fc5e986667319f910e15f4b`, file `Hironaka/Algebra/Local/TransformOrder.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the copy:

- The file is copied whole: no declaration is left out.
- The library's Lean options that differ from Lean's defaults are set after the imports (`autoImplicit false`, `maxSynthPendingDepth 3`).
- No declaration of the file is renamed.
- The header comment of the file says where it was copied from and what was changed.
