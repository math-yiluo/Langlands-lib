# Proof of the intrinsic centralizer mass formula

`Langlands.Endoscopy.Tempered.selfDualFrame` first applies
`RowDiscriminantMass.pullback_nondegenerate` to the inclusion of the
commutator kernel $K$. The self-dual measure on $K$ is therefore additive
Haar. The commutator formula identifies the commuting space with $K$, so
`stabilizerFrame` on the inclusion gives the positive mass.

For a second frame $C:B\to Y$ the hypotheses induce a linear equivalence
$l:B\simeq K$. The pairing on $B$ is the pullback by $l$ of the restricted
pairing. It too is nondegenerate. The transport formula for self-dual
measures applies with the identity as the change of the second argument,
so $l$ carries the self-dual measure on $B$ to the one on $K$.

`SelfDualFrame.transport` pushes the neighborhood in the frame condition
forward by the coordinate homeomorphism. For a compact open subset in
this neighborhood, the preimage has the same volume, and the frames give
identical images in the group. This preserves the stabilizer measure and
its compatibility with the quotient. Applying the argument to $l$ and to
$l^{-1}$ proves the equivalence for the same coefficient.
