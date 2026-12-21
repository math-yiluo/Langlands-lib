# Field values with prescribed characteristic

In Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010),
§§4.2.1–4.2.3, pp. 57–58, the invariant map assigns to a Higgs pair a
section of the twisted Chevalley space. To cut the curve into pieces as in
§4.15, p. 84, it is useful to impose the value of this section on the
scheme into which the torsor maps.

For an invariant morphism $χ : V → C$ over $X$ and a parameter
$a : X_S → C$, `HiggsFiber.fieldSpace` is $V ×_C X_S$ with the induced
$G_{X_S}$-action. It is affine over $X_S$ if $χ$ is affine. Its map
`fieldInclusion` to $V_{X_S}$ is equivariant and monic. Indeed, on test
points this map remembers the $V$-coordinate and the base point already
determines the other coordinate.

`HiggsFiber.fixedFieldEquivalence` identifies the groupoid of Higgs pairs
of characteristic $a$ with that of fppf $G_{X_S}$-torsors with an
equivariant map to this fibre. The proof lifts the field by the pullback
property using the characteristic equation. Equivariance and compatibility
with arrows follow by cancellation of the inclusion. In the other direction
one composes with the inclusion and checks the characteristic equation
after the epimorphism from the torsor. The unit and counit act by identities
on the underlying torsors. This construction works over an arbitrary base
scheme and uses no regularity or choice of a Kostant section.
