# Split tori and the trivial projection

Let \(\rho\) be a representation of a group \(\Gamma\) on an abelian group
\(M\), and give \(\Gamma\) and a group \(W\) topologies. Write
\(\widehat M=\operatorname{Hom}(M,\mathbb C^\times)\) with its evaluation
topology and the contragredient action. For the trivial projection
\(W\to\Gamma\), the cocycle equation on \(z:W\to\widehat M\) is the
homomorphism equation.

## Scalar characters and boundedness

`scalarFamily` gives the additive family of continuous characters
\(m\mapsto (w\mapsto z(w)(m))\). `cocycleOfFamily` turns any such family
into a cocycle. Continuity of the assembled map follows from continuity
of each coordinate in the evaluation topology.

`bounded_iff_unitary_coordinates` says that the image of \(z\) lies in a
compact set if and only if each scalar character has absolute value one
everywhere. A compact set bounds each coordinate norm. If a character
has absolute value greater than one at some \(w\), the values at positive
powers of \(w\) violate this bound. Applying the resulting upper bound of
one at \(w^{-1}\) gives the lower bound at \(w\).

Conversely, endow \(M\) with the discrete topology. The Pontryagin dual
of this discrete group is compact. Composing its circle-valued characters
with the inclusion into \(\mathbb C^\times\) gives a continuous map to
\(\widehat M\), as one sees by evaluation. Its compact image contains
every character whose values have absolute value one.

## Correspondence on the torus

Let \(F\) be a field with a topological ring structure and \(T\) a split
torus over \(F\). Take \(W=F^\times\) and fix a lattice isomorphism
\(e:X_*(T)\simeq M\) on cocharacters over \(F\). `trivialCorrespondence`
applies `splitCharacter` to the scalar family pulled back by \(e\). Thus
\[
  L(z)(\nu(u))=z(u)(e(\nu)).
\]
The identity determines the character and proves multiplicativity.
It also proves injectivity by surjectivity of \(e\). Restricting a
character along cocharacters and transporting by \(e^{-1}\) yields the
scalar family of a preimage.

`trivialCorrespondence_ordinary` verifies `Cover.IsOrdinaryTorusLLC`.
All coboundaries are trivial, so injectivity identifies the fibres.
To pass from unitary coordinates to a unitary character, evaluate on the
finite product from `split_points_prod` and multiply the norms. The
converse follows by evaluation on each cocharacter and surjectivity of
\(e\).

For a torus morphism \(f:T\to U\), suppose that the map of lattices in
the chosen coordinates is an intertwining map \(g\).
`trivialCorrespondence_natural` verifies `Cover.IsNaturalTorusLLC` by
evaluating on \(\nu(u)\) and using \(f(\nu(u))=(f\circ\nu)(u)\).
This calculation isolates the split case with trivial projection used
for the complex Weil group.
