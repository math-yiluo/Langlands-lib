# The pinned pullback for a quasi-split unitary group

In the notation of AGIKMS §§1.7 and 2.5, the Levi has complex GL factors
and a smaller unitary group. `ClassicalTits.Unitary.ArchChart.residual b k`
is the latter group at rank index $k$, in dimension `SplitBC.size b k`
with the parity specified by $b$. This calculation uses the matrix group
with coefficient involution `Complex.conjAe` on all its real points.

For a signed block map $B$ between two cut systems and a corresponding
absolute permutation, `ArchChart.conjugates` computes forward conjugation
by the representative of `unitaryStandardLift`. In the coordinates of
`unitaryLeviEquiv` it sends the GL tuple $x$ to `B.act` with complex
conjugation. Thus a flipped block is transformed by the pinned conjugate
inverse transpose. The residual matrix is unchanged after identifying the
equal residual ranks.

The proof adapts the interval argument of `TitsUnitaryActionProof`.
The preimage of a target GL interval lies in a source GL interval or in
its reflected partner. The middle interval is fixed. For two intervals
mapped in increasing order onto one another, each position has the same
set of inversions with later positions, so the Tits sign is constant
there. The proof expands the intertwining equation for the complex
monomial representative from `linearTits_eq` and cancels these equal
signs. On the reflected interval, the right block of `insertBlocks`
contributes complex conjugation, inverse transpose, reversal and the
alternating signs of `glTwist_entry`. The initial and middle entries
determine the chart coordinates since `unitaryTits_based` puts the
conjugate in the target Levi.

`unitaryTits_pullsBack` reverses this identity for the inverse conjugation
`WeylLift.leviConjugation` used on the full inducing representation. It
satisfies `PinnedBlocks.PullsBack` with the residual `rankPullback`.
`unitaryTits_exists_pullsBack` uses `ClassicalTits.Unitary.rangeStatement`
to obtain the block map for each relative absolute permutation. These
are the coordinates for `PinnedBlocks.unitary_unpins` and the Hilbert
space transport `PinnedBlocks.pinned_model`.
