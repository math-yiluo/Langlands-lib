# A fixed Levi parameter for the reverse integral

The two arrows of a return product need a common parameter space and compact
pictures. The parabolic supplying the cocharacter $\chi$ that represents the
common Levi can be the target of the arrow. `StandardChart.Return.Starts`
expresses the part of `StandardChart.commonStart` needed in this situation.
Given a lift $\varphi$ of the twisted complex parameters to the unramified
characters for $\chi$, there is a set $\Omega$ meeting the image of $\varphi$.
Every admissible finite-length unitarizable smooth inducing representation in
the specified universe admits a `ContinuedPair` with region $\Omega$.
The region is thus common to the inducing representation and its irreducible
images for this direction. The two directions can have different regions.

`starts` chooses a split component and root presentations for the two
parabolics. The proof of `starts_aux` adapts the construction in
`IntertwiningContinuation` to cocharacters $\xi,\psi$ with centralizer equal
to that of $\chi$. The presentation gives point decompositions, compatible
quotient measures and compact factorizations. The character decay and
squared modulus results for the root presentations supply the hypotheses of
`cone_start`. This gives an open region in parabolic coordinates with a
translate of the unitary twists and the required bounds for convergence.

Pull this region back by `characterComparison`. The identity `matchLift`
follows by evaluating characters on the image of every rational Levi point
under the given Levi equivalence. It identifies the given lift in these
coordinates with `pointLift`, so the translate at the zero unitary parameter
provides a point of the pullback. For each inducing representation, transport
it to the presentation, use local domination on the twist saturation and
apply `parabolicLevi_intertwiningConclusion_of_dominated`. Restrict its
rationality conclusion to the open region. The coordinate changes on both
compact pictures and `operatorSquare` identify the resulting family with
the common Levi integral. `pairContinuation` now gives the desired pair.
