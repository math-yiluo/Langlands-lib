# Matrix weights of cocharacters

For a matrix representation \(\rho\) of an affine group scheme over
a field \(k\) and a cocharacter \(\chi\), `cocharacter_integral` shows
that the eigenspaces of \(d\rho(d\chi(1))\) with eigenvalues in the
image of \(\mathbb Z\to k\) span the representation.

Restrict \(\rho\) along \(\chi\). The character spaces of this
representation of the multiplicative group span by
`iSup_characterSpace_eq_top_of_isSplitTorus`. Every character is
a power \(z\mapsto z^m\). On its character space the tangent
matrix acts by the coefficient of \(\epsilon\) in the value of the
character at \(1+\epsilon\) by `tangentMatrix_mulVec_of_mem_characterSpace`.
The coefficient is \(m\) by `characterValue_powerHom_gmInfinitesimal`.
The identity `tangentMatrix_restrict` then gives the result for \(\rho\).

At complexified infinite places the group scheme uses `ULift ℂ`.
`complexMatrix` applies the ring equivalence to \(\mathbb C\) entrywise
to its differential. `realWeights_cocharacter` pulls the span of real
eigenspaces back along the same coordinate equivalence. The pullback
contains every integral eigenspace and hence the entire space.
`complexMatrix_commute` uses `kernelDifferential_commutator` to show
that vectors with zero bracket give commuting matrices. These are the
two properties required in `CasimirTraceGram`.
