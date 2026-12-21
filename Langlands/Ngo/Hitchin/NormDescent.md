# Descent of the cameral norm to the regular open

Let $Y$ be the curve over the parameter scheme, $O$ the inverse image of
the regular locus, and $p:Z\to Y$ a map through the split cameral cover.
Assume that $p$ is quasi-compact and surjective and that its restriction
to $O$ is étale. Give $Z$ a compatible action of a finite group, transitive
on geometric fibers over $O$, and take a regular torus chart respecting
the deck action. The lattice representation is the restriction of the
cameral representation along the given map into the extended Weyl group.

`UnitRestriction.openNorm` is a group-scheme homomorphism on $O$ from
the restriction of a power of the restricted units to the restriction of
the specialized centralizer. The construction first forms `localNorm`.
On tests over $O$, `ambientLift` regards a lift to the restricted cover
as a lift over $Y$. The pullback square for restriction shows that all
such lifts arise in this way. The base change equivalence on points
transports the product formula `normAt` in the resulting frame to the
groups over $O$. Compatibility with restriction follows from
`ofLift_restrict` and `normAt_natural`.

`localNorm_independent` uses `normAt_eq` to compare any two lifts.
The restricted cover is faithfully flat and quasi-compact, so
`LocalGroupHom.descend` applies. `openNorm_points` recovers the product
formula at any lift. If a global group homomorphism on $Y$ extends
`openNorm`, `comp_eq_of_openNorm` computes it on all tests mapping into
$O$. Evaluating on tests over the regular part of $Z$ then gives the
homomorphism in the tautological frame by `regularNorm_of_openNorm`.
Existence of an extension across the complement is a separate question.

This constructs the regular-locus norm in the induced torus argument of
Ngô, *Fibration de Hitchin et endoscopie*, Lemma 6.6, pp. 30–32, used for
*Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3,
pp. 72–73.
