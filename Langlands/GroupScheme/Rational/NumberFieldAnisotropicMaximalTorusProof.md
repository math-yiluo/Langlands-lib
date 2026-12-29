# An anisotropic maximal torus from a finite place

`numberFieldAnisotropicMaximalTorus` proves
`NumberFieldAnisotropicMaximalTorusStatement`. Let $G$ be semisimple
and simply connected over the number field $F$. Choose a finite place
where $G$ becomes quasi-split, using `almostAllPlacesQuasiSplit` and
infinitude of the finite places. Write $K$ for the completion.

## A local torus

Simple connectedness persists over $K$. The theorem `localEllipticTorus`
gives a maximal torus in $G_K$ for which the geometric cocharacter
lattice of its inverse image on the simply connected derived cover has
zero Galois invariants. In `local_torus`, semisimple perfectness
identifies the derived subgroup with $G_K$. The covering is now a central
isogeny onto a simply connected group and therefore an isomorphism.
Transport the maximal torus on the cover along this isomorphism to get
$S\subset G_K$. Every $K$-cocharacter of $S$ is zero since base change
to the algebraic closure is injective and lands in the Galois invariants.

## Approximation in Lie algebra coordinates

The lemma `approximate` adapts the Lie centralizer argument of
`simultaneousRealMaximalTorusApproximation` to one completion. It works
for any dense extension of characteristic-zero fields with complete
nontrivially normed target. Choose finite coordinates on the Lie algebra
of $G$ and extend them to $K$. The theorem
`Lie.exists_open_identityComponent_elementCentralizer_conjugate` gives
a nonempty open set of vectors for which the identity component of the
centralizer is conjugate to $S$. Density in each coordinate gives a
vector over $F$ mapping into this open set.

Take the centralizer $C$ of the corresponding Lie algebra element over
$F$. This is a closed subgroup, smooth by Cartier's theorem. Naturality
of the Lie coordinates identifies the extended element with the vector
in the open set. Both the centralizer and its identity component commute
with the field extension. Thus $C^\circ_K$ is conjugate to $S$ in $G_K$.
The torus property and maximality descend to $C^\circ$. Finally, any
$F$-cocharacter of $C^\circ$ gives a $K$-cocharacter of $S$ and so
vanishes by injectivity of base change. Applying
`isAnisotropic_of_cocharacter_eq_zero` finishes the proof.
