# Endoscopic transfer on the residue Picard functor

`twistedEndoscopicPicard` proves `TwistedEndoscopicPicardStatement`, the
twisted cameral formulation of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, (3.11.1) and Lemma 3.11.2, pp. 54–55.

Extend the residue field $K$ to the algebraically closed field $L$.
`EtaleRightTorsor.nonempty_discFrame` gives a frame of the common torsor
on the entire extended disc. Fix any such frame. The parameter in this
frame determines a homomorphism from the endoscopic invariant ring into
$L[[t]]$. Extending its scalars from $k$ to $L$ gives an arc on the split
quotient. By `generic_extension` and `transferArc_regular` the transferred
arc has nonzero discriminant. The discriminant factorization then implies
that the resultant is nonzero. By `extendArc_resultant` its value is
exactly the power series in the statement.

Good characteristic persists over $L$. Use `cameralRootOpen` for each of
the two fixed models to obtain smooth affine models representing the split
root functors. `HasTransfer.splitDiscExtension` compares the given map
after extension of the disc with the endoscopic map between these models
specialized at the two arcs. This comparison identifies the maps as well
as their sources and targets.

`endoscopicPicard` now gives a generic isomorphism and computes the Lie
colength as the order of the resultant over $L$. Apply
`hasResidueKernel_of_extension` to carry these two facts back to the
original map over $K[[t]]$. It constructs the Picard sequence there and
identifies the kernel on affine tests after Weil restriction to $k$,
including its dimension and geometric product decomposition.
