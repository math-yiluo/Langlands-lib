# The determinant permutation after the Aubert assignment

`SwapDeterminantStatement` treats an even orthogonal row with an index-two
presentation of its point group. It uses the packet assigned by the
Aubert models and a block identification for the swap. It also requires
regularity of the Haar measure. This is the disconnected case of the
residual component rule for the paired Levi comparison in AGIKMS §6.3.

`SwapDeterminant.Data` specifies a determinant action on the original
tempered packet and the terminal comparisons of `TerminalDeterminant.Pair`
for each of its pairs, using the same models as the assignment. The
comparison includes the signed outer trace condition. These are inputs
to this result. The two rows have the same group by injectivity of the
group index. `transported` expresses the original determinant twist in
the coordinates of the assigned row.

There is an action of this twist on the assigned packet, with the
prescribed determinant change in every pairing. For each parameter
component the identity or the chosen outside involution, according to
membership in the determinant kernel, satisfies `ResidualComponent`.

The result follows from commutation on the assigned terminal images,
`Swap.Blocks.det` and `Swap.Blocks.pairing_mkQ`. In the co-tempered
packet the correction character is common to the two occurrences, so
the determinant law survives the change of pairing.
