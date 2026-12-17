# The centralizer of a regular toral tangent vector

`Langlands.Ngo.toralCentralizer` proves
`Langlands.Ngo.ToralCentralizerStatement`. This is the split toral
case of the centralizer description in Ngô Bảo Châu, *Le lemme
fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010),
§1.4, pp. 12–13, in particular Lemma 1.4.3. The chosen toral lift
specifies the torus explicitly. The general description by twisting
along the cameral torsor lies outside this statement.

Let $p$ be a split pinning of $G$ over a field $k$, with torus
inclusion $i:T\to G$, and assume `GoodCharacteristic` for its base.
Take any commutative $k$-algebra $A$ and a tangent $\xi$ of $T$ over
$A$ with coordinates $x$ satisfying `IsToralTangent`. If the full
root product evaluates to a unit, every $g\in G(A)$ fixing $di(\xi)$
comes from $T(A)$. Together with `toralVector_fixed` and monicity of
$i$ this yields the unique torus factorization in
`ToralCentralizerStatement.fixed_iff`.

The proof `toralCentralizer_of_weylFree` combines four steps.

1. `ToralStabilizerCoordinates` evaluates root coordinates at the
   dual-number conjugation equation. They vanish on stabilizer
   points. The cotangent weights then control agreement of points
   to every order at the identity.
2. `ToralStabilizerConjugation` applies this comparison at the
   universal point of the conjugate torus. Separation in the torus
   coordinate ring after scalar extension gives commutation with $T$.
3. `ToralStabilizerNormalizer` extends commutation to every
   refinement and uses the maximal torus centralizer theorem to
   place $g$ in the normalizer. Rigidity reduces centralization to
   field-valued specializations. On each such test the normalizer
   quotient supplies a constant representative fixing the vector.
4. `ToralStabilizerWeyl` identifies the representative's action on
   characters with a Weyl element. Freeness forces it to be the
   identity. The representative therefore centralizes $T$.

It follows that $g$ centralizes $T$ over $A$. A final application of
`maximalTorusCentralizer` gives its factorization through $i$.
`toralCentralizer` supplies the freeness input by `toralWeylFree`.
