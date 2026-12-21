# Transport of the descended character

The character used in [orbit transport](OrbitTransport.md) is a character on the first cohomology of the stabilizer. `OrbitTorus` identifies the abstract coefficients $A$ of the source orbit with the geometric points of a torus $T$ over $F$, equivariantly over a separable closure $K$. Its `pairing` uses the [positive descended Tate pairing](DescendedTorusPairing.md) after this identification.

Suppose the target orbit has coefficients $U(K)$. `Realizes` says that the morphism $f:T\to U$ agrees on stabilizer elements with the given map of pointed orbits in the two coefficient systems. `cohomology` proves equality of the two induced maps on locally constant first cohomology. On a representative cocycle, each value comes from a stabilizer element, so the assertion follows from `Realizes` before passing to cohomology.

For fixed dual points $s,s'$ with $s=f^\vee(s')$, `pulls` applies [naturality of the local cup product](../LocalDuality/TorusCup.md) to this equality. When the two characters come from these points it proves `Transport.PullsCharacter`.

In `pulls_of_projection` the source character is the restriction of a pairing of torus complexes at a Weil cycle. The hypotheses include adjointness of the kernel inclusion and the dual projection, with the latter taking the degree-one coordinate of the cycle to $s$. `ClassPairing.restrict` computes the restricted character as `pairing` at $s$, so `pulls` applies. This argument still needs the geometric realization of the stabilizer map, the dual pullback and the indicated adjointness for the given diagram.
