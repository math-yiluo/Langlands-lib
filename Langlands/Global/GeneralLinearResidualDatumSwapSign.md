# A sign test at one pair of positions

For two fixed positions $i,j$, `DatumGramContour.HasSwapSign` tests the
swap $(i\,j)$ on images of the section in each supported Weyl slot $t$.
The parameter $z$ is imaginary and sufficiently close to zero, with
$z(t^{-1}i)=z(t^{-1}j)$. The test asks for an image $u$ under $t$ whose
image under the swap at $z\circ t^{-1}$ is $-u$.

`HasSwapSign.unitarySigns` assumes the positions are distinct, all
block ranks are equal, and the coefficients have `HasUnitaryValues`.
For any source pair $k,l$ occurring in `dominantPairs`, a product of
two permutations interchanging positions sends $k,l$ to $i,j$.
Equal ranks ensure this permutation $t$ belongs to the Weyl support.
On $z(k)=z(l)$, the conjugation identity
$(i\,j)t=t(k\,l)$ and the inverse image under $t^{-1}$ transfer the
minus sign to $(k\,l)$ on the original section. Since $z$ is fixed by
that swap, composition with an arbitrary slot $w$ and negation give
opposite images under $w(k\,l)$ and $w$. The pairing formula
`HasUnitaryValues.neg_of_images` transfers this to the coefficients.

`HasDatumPacketEvaluation.speh_of_swap_sign` deduces the Speh shape for
exponents with antitone real parts under this sign test for every
contour and coroot chart. Equal ranks follow from the packet evaluation.
`cuspidalPairGrowth` gives the ordered pair clearings and hence the
initial inversion products. Their chamber comparison supplies a
continuation with the required imaginary values, so
`speh_of_unitary_signs` applies. The action of the fixed transposition
is a hypothesis.
