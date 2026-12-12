# Separation of powers of a block scalar modulo the center

These lemmas supply the geometric hypotheses of `Jacquet.strict_bound_of_coinvariant_functional` for the cover of a general linear group. They follow from the matrix formulas in `BlockIwahoriDefinitions` and the injectivity theorem in `PrincipalBlockFactorizationProof`.

`diagonal_nhds` uses openness of the valuation sphere at one to impose valuation one on every diagonal entry of projected subgroup elements. In `disjoint_powers`, meeting cells would give $l^{-1}g^i=g^jr z$ with $l,r$ in that subgroup and $z$ central. The projection of $z$ is scalar. Taking diagonal entries in a fixed block where $g$ projects to the identity shows that this scalar has valuation one. A block with valuation strictly between zero and one then forces $i=j$.

`factor_unique` projects an equality of lower–Levi–upper products. The linear factorization is unique by `BlockShape.iwahoriProduct_injective` applied to the full group. Both radical factors come from sections and are therefore determined by their projections. Cancelling them gives equality of the Levi factors in the cover.
