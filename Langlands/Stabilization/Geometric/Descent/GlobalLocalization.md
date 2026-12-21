# Localization of fields and trivial central data

The localization of a global $K$-group in Arthur, *A stable trace
formula I*, §4, uses a comparison of geometric points and the action
of Galois groups. `ClosureMap.ofAlgebra` supplies this comparison
for any extension $F\to K$ of characteristic-zero fields. Choose an
extension $e:\bar F\to\bar K$ to the algebraic closures, which are
separable closures in this case. The map of spectra is over $F$
because $e$ extends the given field map. Continuous restriction $r$
of automorphisms satisfies
\[
 e(r(\sigma)(a))=\sigma(e(a)).
\]
Contravariance of the spectrum gives the required commuting square.

For the trivial central data of §§1–2 of *A stable trace formula II*,
`TrivialQuotient.torus` uses the rank-zero split torus in every
component. Its unit section is closed and central. Every test point
is the unit, which the frame isomorphisms preserve. Two homomorphisms
out of this torus agree since its identity morphism equals the unit
point over the torus itself.

`globalTorus` identifies the base change at each place with the local
rank-zero split torus by the split torus base-change isomorphism.
Precomposing the two local embedding maps by the inverse isomorphism
reduces their equality to the uniqueness just proved. This works
for any global $K$-group. The continuous character `globalCharacter`
is trivial on principal points and unitary. Its restriction to every
finite set of places is the unit character because the product of
the local central point groups is trivial.
