# Local constituents detected by a compact product

In §3.5, p. 161 of *The Endoscopic Classification of Representations*,
Arthur uses the local components at places in $S$ of representations
unramified outside $S$ in the discussion before (3.5.9). The following
criterion derives the individual occurrences needed for this use of
components.

The first assertion of `HeckeFactorOccurrenceStatement` concerns any
unitary action $\pi$ on a complex Hilbert space. `CompactProduct` asks
for bounded operators $A,B$ such that $A$ lies in the bicommutant of
$\pi$, $B$ lies in its commutant, and $AB$ is compact and nonzero.
Under this hypothesis there is a nonzero irreducible closed invariant
subspace. The criterion uses no topology on the group.

For a localization $K$ with compact coordinates $C$, `atEmbedding` is
the homomorphism from the local group into the adeles obtained by
inverting the point identification at the place and inserting the result
there. For every label with outside fixed vectors over a retained datum
and every place in $S$, `Detected` asks for a nonzero global test
operator equal to $AB$ with the two commutation properties for the
restricted action. The global test operators are trace class.

Assume the coordinate data and unitarity for these global labels.
Assume also `Exhausts` at each corresponding local datum for every
retained datum. This requires the expansion to represent, up to unitary
equivalence, every continuous topologically irreducible unitary action
in the global Hilbert space universe there. Under these assumptions and
`Detected`, the second assertion gives `SingleFactors` for $C$, hence
an actual nonzero intertwiner from some unitary local label at each
place. Exhaustion is a separate hypothesis and the conclusion concerns
one place at a time.
