# Pullback of integral prime-to-p levels

Kottwitz, *Points on some Shimura varieties over finite fields*, §§5–6,
printed pp. 390–393, makes the four entries of the prime-local PEL moduli
problem contravariant in the test scheme. The same source describes the
restriction and Hecke maps by precomposition of the prime-to-p frames.
Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
§III.1, printed pp. 90 and 94, extends the connected class functors to
locally Noetherian schemes by taking the product over connected components.

`P` supplies the Picard and tensor prerequisites for duals and the
base-change hypotheses for duals and polarizations. The scalar comparison
`hAway` identifies the prime-to-p profinite coefficient ring with the
integral adeles away from `p` and identifies their rationalizations,
compatibly with the full comparison. It gives the away Tate module and
twist their adelic scalar actions. The hypothesis `compatibility` says
that the finite Weil pairings commute with the torsion and roots-of-unity
transition maps, so they give the pairing on the Tate systems.

For a base morphism `b : T ⟶ S`, the pullback of a quadruple uses
`HarrisKottwitzPrimeLocalTuple.pullbackOver`. At a geometric point of `T`,
the inverse Tate comparison carries the orbit at its image in `S` back
to the pulled-back Tate module.
The comparison is linear for the localized order action extended to the
away scalar ring. The Weil pairing for the pullback is computed by the
same comparison in both variables. To show this for a localized
polarization, use tensor induction, applying ordinary Weil base-change
naturality to an actual homomorphism to the dual in the pure tensor case.
The equality of pairings uses the same line of twist values on the two
Tate modules since the geometric test spectrum is unchanged.

Path transport and isomorphisms of tuples commute with the corresponding
Tate comparisons. The conjugation equations allow both operations to
be applied to the underlying functions in the orbit, where they commute
with precomposition. This proves well-defined pullback on leveled
isomorphism classes and compatibility with every tame transporter.

The canonical isomorphisms comparing identity, direct and successive
pullbacks preserve the orbits. Their Tate maps agree with the corresponding
identity and composition comparisons, including restriction along the
identity of the geometric test spectrum. These isomorphisms give the
pullback laws for the quotient on connected bases.

`WithAwayLevel.classTowerPresheaf` takes the product of those quotients
over the actual open connected component schemes. A component has its
own prime-to-p isomorphism relation and its own polarization multiplier.
For each component of `T`, `classTowerPullback` selects the factor for
its image component in `S` and uses the restriction of `b` between those
component schemes. `classTowerPullback_componentInclusion` identifies
pullback along a component inclusion with projection to that factor,
transported along the canonical inclusion of its sole component. The
restrictions of the identity and of a composite
give the identity and the composite on the connected factors. This proves
the presheaf laws on the full category of locally Noetherian schemes over
the prime-local base. Naturality on each factor gives compatibility with
every tame level inclusion and Hecke translation.
