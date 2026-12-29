# A common dense regular locus for the induced action

The proof of [TwistedChamberBlocksStatement](TwistedChamberBlocks.md)
starts with `chamber_character`. It fixes an upper inclusion and a tempered
presentation. Take the induced action \(P\), compact realization
\(R_s\) and weight \(W\) from the assumed weighted family.
The `TwistedInductionStatement` hypothesis gives the uniform finite polynomial
expansion on compact sets, including the operator at the origin.

Choose a decreasing countable neighborhood basis \(U_n\) at the
identity of the ambient group. The cofinality hypothesis supplies
an open subgroup \(N_n\subseteq U_n\), its block \(D_n\) and an
open dense regular set \(S_n\). The subgroups themselves need
not be nested.

Given a section \(f\) at zero, apply smoothness of \(P_0\) to
\(R_0^{-1}f\). Eventually \(N_n\) lies in the resulting open
stabilizer. The translation law then says \(f(xk)=f(x)\) for
\(k\in N_n\). The fixed space is the whole image of the block
inclusion, so \(f\) belongs to all sufficiently late blocks.
Apply this to finitely many generators to obtain `CoversFinite`.

The [height torus](SpectralMeasureProof.md) is compact Hausdorff
and hence Baire. The intersection of the \(S_n\) is dense and
each block is regular on it. The intersection need not be open.
Since \(W\) realizes every block,
the two weights agree on any intersection of block images.
Conversely any operator family realizing these blocks equals
\(W\) on every vector by eventual membership. This gives the
trace identity for every realizing family in `blockCharacters`.
For each selected block, `CofinalBlocks` already supplies a list
of factors along the prescribed coroot rays whose product equals
the block's Laurent denominator times a regular function. The
construction of `TraceBlocks` retains this equation separately for
each block. It does not require a common denominator.

`twistedChamberBlocks` applies this construction to each strict pair
at the chosen lower level. Passing from the original frame to itself
has identity dual by uniqueness in
[SpectralChangeProof](SpectralChangeProof.md). Membership in the
generating set thus implies the required membership in its span.
