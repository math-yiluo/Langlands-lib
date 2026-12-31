# Torus points and tangent vectors with matching character labels

## Conjugation over a test algebra

Let \(G\) be a group scheme over a field \(F\), let \(l/F\) be a field
extension and let \(m:T\to G_l\) be a homomorphism from a commutative
group scheme. For \(g\in G(l)\), an \(l\)-algebra \(A\) with compatible
\(F\)-algebra structure and \(t\in T(A)\), `conjugatedTorusPoint m g t`
is the element
\[
 g_A\,m(t)\,g_A^{-1}\in G(A).
\]
Here `Lie.affineBaseChangeEquiv` identifies \(G_l(A)\) with \(G(A)\).
This extends the formula of `Chart.point` to test algebras and allows a
choice of homomorphism and conjugating point. The definition itself needs
no splitting hypothesis.

For a split torus \(T\), `conjugatedTorusPoint_specialize` recovers this
point from the value at `SplitCharacterPoint.universalPoint` over the group
algebra \(l[X^*(T)]\). The specialization uses `pointLift t`, which sends
each monomial to its character value at \(t\). It commutes with the
homomorphism and with the base change equivalence, and transports the
constant conjugator to \(g_A\).

## From field points to algebra points

`affineMap_eq_conjugatedTorusPoint` assumes that \(G\) is affine and
\(l\) is infinite. Take an \(F\)-embedding \(j:l\to E\), split tori
\(T/l\) and \(U/E\), maps \(m:T\to G_l\) and \(n:U\to G_E\), a point
\(g\in G(E)\), and a lattice isomorphism \(w:X^*(T)\to X^*(U)\).
Suppose every \(t\in T(l)\) has a witness \(s\in U(E)\) satisfying
\[
 j_*m(t)=g\,n(s)\,g^{-1},\qquad
 j(\chi(t))=(w\chi)(s)\quad\text{for all }\chi.
\]
For any \(F\)-algebra map \(f:A\to B\) over \(j\), with \(A\) an
\(l\)-algebra and \(B\) an \(E\)-algebra, take \(t\in T(A)\) and
\(s\in U(B)\) satisfying the character identities along \(f\). Then
\(f_*m(t)=g_B\,n(s)\,g_B^{-1}\).

The proof evaluates an arbitrary regular function of \(G\) at the two
universal points, using conjugator \(1\) on the first side. This gives
polynomials in the two character group algebras. Transport the first
polynomial by sending a term \(c[\chi]\) to \(j(c)[w\chi]\). For matching
points the transported evaluation agrees with the image of the original
evaluation, term by term. In particular, the transported polynomial and
the second polynomial agree at all the chosen field witnesses.

These witnesses detect equality of polynomials. Indeed, evaluation of
the monomial indexed by \(\psi\in X^*(U)\) at the witness for \(t\) is
\(j((w^{-1}\psi)(t))\). Distinct labels give distinct multiplicative
functions on \(T(l)\). A dual lattice functional distinguishes two
different characters, and `exists_torus_characterValue_eq` realizes its
powers on units of \(l\). Equality of the powers on every unit would force
equality of the exponents by `FlagCore.eq_of_forall_zpow_eq`.
Now `linearIndependent_monoidHom` forces the coefficient of each monomial
in the difference to vanish. Specializing at the given algebra points
gives equality for each regular function, hence equality in \(G(B)\) by
`affinePointEvaluation_injective`.

## Tangents in the chart

`Chart.MatchesTorus.exists_tangent` applies this comparison to the torus
of a split pinning over \(l\) and the chart torus over \(K=F^{\mathrm{sep}}\).
The two label maps identify their character lattices via \(D.X\), and
`Chart.MatchesTorus` gives the field witnesses. The local field \(F\)
is infinite, so its extension \(l\) is infinite as well.

For \(X\in\operatorname{Hom}_{\mathbb Z}(D.X,l)\), choose a tangent over
\(l\) by `exists_isToralTangent` and the geometric tangent for \(j\circ X\)
by `Chart.toral`. On both tangents every character has constant term one.
Its infinitesimal coefficient is the given coordinate by `IsToralTangent`
and `LeviCoordinates.coordinates_apply`. Thus the two points match over
the map of dual numbers induced by \(j\). Their ambient images agree
after the prescribed conjugation. In Lie coordinates this says that
`lieAlongEmbedding` carries the chosen toral vector to
\(C.\mathrm{expand}(j\circ X,0)\). This supplies the toral comparison in
`Chart.exists_chevalleyLieCoordinates` under the same torus hypothesis
used for the root vectors in `FacetLabelledTorus`.
