# Constructing the signed compact tests

The theorem `signedFiltration` proves `SignedFiltrationStatement`, in the
same universes `h`, `o`, `k`. It realizes the hypotheses of
`exponentialFiltration` for the signed twist on the general linear group in
the given simultaneous triangular coordinates.

The matrix algebra carries the entrywise maximum norm. Ultrametricity makes
this norm submultiplicative, so the algebra is a normed algebra over the
base field. Completeness and the ultrametric inequality follow from the
finite product of copies of the coefficient field. The unit group embeds
openly in the algebra.

From `signedTrace` the signed adjoint is unital, reverses products and
sends each group element to the inverse of its twist. Thus `involutionPush`
gives compatible exponential charts, the neighborhood of the identity in
the fixed group and a normalization result valid for any compact open
lattice. The forms, brackets and endomorphisms furnished by `signedBrackets`
realize all the algebraic identities of `exponentialFiltration`.

Apply `signedDirections` and `signedContraction` to the same principal
torus. The private lemmas `upper` and `lower` show that strictly upper
triangular matrices are exactly the fixed points of strict upper
projection, and that lower triangular matrices form its kernel. Injectivity
of the coordinate map therefore gives the two direction tests and transfers
the contraction estimates. By continuity the ambient direction tests apply
on a neighborhood of zero inside the exponential chart. The trace formula
in `signedShift` identifies the sum of adjacent entries with the trace
against the opposite shift. Taking field trace gives $\beta_0((0,z),y)$.
The private lemma `phase` then uses bilinearity and the additive character
identity at the negative argument to obtain the inverse phase.

Now `exponentialFiltration` yields the lattice and sequence. Use the
normalization result for precisely this lattice, so the rescaled Haar
measure has the required chart volume along the sequence. Applying the
compact test conclusion with this rescaled measure and the stated orbit,
support and homogeneity hypotheses finishes the proof.
