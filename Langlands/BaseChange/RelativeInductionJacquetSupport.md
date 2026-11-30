# Constituent support for relative induction after Jacquet

Let \(M\) be a standard product Levi over a finite extension of \(\mathbf Q_p\)
with supplied local-field topological data. Fix two standard refinements.
Suppose an irreducible smooth complex representation \(\pi\) of \(M\)
is a subquotient of the unnormalized relative induction of an irreducible
cuspidal \(\xi\) on the first refinement.
`RelativeInductionJacquetSupportStatement` says that every irreducible
smooth subquotient of unnormalized relative induction of the relative
Jacquet module of \(\pi\) on the second refinement occurs in that same
cuspidal induction. Neither refinement is required to be proper.

In positive rank the proof writes the two standard parabolic inclusions as flattened block
refinements. Twisting \(\xi\) by the inverse relative half modulus preserves
cuspidality and converts its induction to normalized refined induction. The
relative induction–Jacquet comparison cancels the two half moduli in the
second representation. The cuspidal coefficient factors over the coarse
blocks, and normalized refined induction identifies its induction with the
external tensor of the block inductions. The normalized constituent support
theorem then applies block by block. Transport along the representation
equivalences gives a subquotient of the original unnormalized induction.
Carrier lifts allow the field and the three representations to have
independent universe levels.

In rank zero the Levi is trivial. A subrepresentation surjecting onto
\(\pi\) has a nonzero vector. A functional taking value \(1\) on that
vector and a nonzero vector of the desired irreducible constituent give a
nonzero intertwining map from that subrepresentation. Irreducibility makes
the map surjective.

This is the ordinary constituent comparison used in Rogawski,
*Trace Paley–Wiener theorem in the twisted case* (1988), §11,
proof of Proposition 11.2 (printed p. 229). The Lean proof uses
general linear block decompositions and retains the actual common
cuspidal induction, without asserting an identity of twisted traces.
