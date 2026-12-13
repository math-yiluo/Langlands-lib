# Uniform admissibility on a local cover of the general linear group

`cover_uniformAdmissibility` bounds the rank of the fixed vectors for each
open subgroup, uniformly in the smooth irreducible complex representation.
The group is a locally split central extension of $GL_{s+1}(F)$ by $\mu_n(F)$
over a nonarchimedean local field, with $n$ nonzero in $F$. The vector spaces
and the field lie in the same universe. This adapts the method of
`RationalPointsUniformAdmissibilityReduction` to the finite cover using the
Cartan decomposition with a finite set of residual factors.

## Choice of level

`exists_normalized_kpGoodLevel` chooses a good lifted principal level inside
the given open subgroup, normalized by the entire integral preimage. Conjugation
maps the product of that compact preimage and the identity into level zero.
The tube lemma therefore gives a single identity neighborhood whose conjugates
are all inside level zero. Choose the good level inside the intersection of
this neighborhood with the given subgroup. Its projection is stable under
integral conjugation. Uniqueness of the lift inside level zero then gives
stability upstairs, in both directions by inversion.

## Cartan factors and dimensions

The Cartan lattice homomorphism supplies the noncentral generators. The good
level has the required opposite unipotent, torus and unipotent factorization.
Antitonicity of the lattice exponents gives the two contraction inclusions,
and the lattice lifts commute with the covered torus. Central generators can
be added to the lattice homomorphism without affecting these properties.

Choose finitely many central generators whose determinant orders generate the
image of the centre as a monoid. This leaves an order-zero central remainder
in each Cartan expression. The remainder lies in a compact subgroup by
`isCompact_kpCentralDeterminantOrder_ker`. Adjoining it to the integral preimage
still gives a compact group normalizing the level. The residual factors in
`exists_kpCartanCover` already form a finite set.

These data give the fixed-level dimension bound via
`Hecke.nonempty_fixedLevelSandwich_of_residual_iwahoriCartan`.
`cover_isAdmissible_of_isIrreducible` supplies the finite dimensionality needed
to apply it, by pulling back to the full standard Levi and using the cover
cuspidal theory. Fixed vectors for the original open subgroup lie in the
fixed space for the smaller chosen level, so the same bound works.
