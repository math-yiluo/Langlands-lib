# Finite étale pullback of simultaneous normalizations

`NormalizationFamily.etaleLift` is an internal construction for the comparison
in `RelativeEquivariantNormalizationStatement`. Given a finite type family
$Y\to A$, a finite étale $Y'\to Y$ over $A$, and a normalization family
$M$ over $S\to A$, choose any pullback $Z'=Y'\times_Y M.Z$. Its projection
to $Y'$ together with its composite to $S$ defines a normalization family
for $Y'$. Both projection formulas are proved. The test scheme $S$ is arbitrary.

The proof first treats a simultaneous normalization $\xi:Z\to Y$ of a
finite type $Y\to S$. An open dense on each fibre contains every generic
point of $Y$. Indeed, such a point is generic in its residue-field fibre
by injectivity and continuity of the fibre inclusion. The fibre is
Noetherian, so its corresponding irreducible component contains a nonempty
open. Density gives a specialization in the given open, hence membership
of the generic point. This argument in `mem_of_generic_of_dense_fibers`
uses no finiteness of the set of components of the total space.

For finite étale $Y'\to Y$, `IsSimultaneousNormalization.of_finite_etale`
pulls back the isomorphism open. Density on each fibre follows by openness
of the induced fibre map. Both vertical finite étale maps carry generic
points to generic points by flatness. Birationality of $\xi$ carries the
source generic points to target generic points, so the new open contains
the generic points on both sides in the sense of
`isBirational_of_isIso_morphismRestrict`. Properness follows from base
change and composition, and smoothness of the source over $S$ follows by
composition with an étale morphism. Pullback pasting and cancellation give
the square over $Y'\times_A S\to Y\times_A S$ used for `etaleLift`.

Finally `IsGenericallyEtaleCurveCover.of_finite_etale` shows that composing
a cover with a finite étale surjection retains all the cover hypotheses.
The same open of the base curve works by composition of étale morphisms.
