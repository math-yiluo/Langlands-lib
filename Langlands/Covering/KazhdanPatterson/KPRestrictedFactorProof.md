# Extracting the factor at a product level

`kpRestrictedFactor` proves `KPRestrictedFactorStatement`.

Choose a nonzero vector $x$. Strong continuity gives an identity neighbourhood $U$ on which the displacement of $x$ is less than $\|x\|/4$. We construct a family of subgroups $L_i$ with finite-dimensional local compressed algebras and $L_i=K_i$ almost everywhere, such that every element of their product is a product of two elements of $U$.

First pull $U$ back to the product with the level imposed at all coordinates. A finite set of coordinates controls membership there. Outside this finite set and the finitely many places of exceptional Hecke behaviour, retain $K_i$. Elements supported on these retained places and in the level belong to $U$. Pull $U$ back again, this time imposing the level only on the retained places. A basic product neighbourhood now allows arbitrary sufficiently small subgroups at the exceptional places. Choose them with finite-dimensional compressed algebras. The two restrictions of any product element give the required factorization. This argument uses continuity of inclusions from the principal restricted products.

Changing finitely many levels gives an algebraic isomorphism by the identity on coordinates. Unitarity and the triangle inequality bound the displacement on the new level by $\|x\|/2$. As in `UnitaryOccurrence.exists_fixedSpace_ne_bot`, the closed convex hull of the orbit therefore avoids zero. Its element of least norm is fixed, by the parallelogram identity. This step works for any subgroup satisfying the displacement bound.

Apply `kpRestrictedHeckeBound` to the new product, whose single-place actions are unchanged. The resulting finite-dimensional algebra and the nonzero fixed space allow `kpDiscreteFixedSpaceOccurrence` to extract the irreducible subspace with scalar compression. Surjectivity transports joint irreducibility and the compression formula through the change of levels. The original distinguished subgroups away from the finite set of changes still fix this subspace pointwise.
