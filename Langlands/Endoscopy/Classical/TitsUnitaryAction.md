# The unitary action in diagonal block coordinates

`Langlands.Endoscopy.ClassicalTits.Unitary.ActionStatement` specifies the
matrix action of the based representative of AGIKMS §1.7, pp. 23–24, for the
quasi-split unitary groups of both parities. Use the signed antidiagonal basis
of Appendix A.3, pp. 140–142, over a quadratic extension $E/F$ of p-adic fields.

A `Chart` for cuts $c$ is a group isomorphism from the product of the indicated
GL groups over $E$ and the remaining unitary group onto the actual Levi of
`QuasiSplitUnitary.standardParabolic`. `Reads` specifies the isomorphism by
requiring the GL factors to be the initial diagonal submatrices and the smaller
unitary factor to be the middle diagonal submatrix. These are indexed using
`SplitBC.LeviBlocks.blockMat` and `midMat`, which depend only on the flag and
the size of the matrix. The reflected blocks are determined by the unitary form.

The statement asks for these isomorphisms simultaneously for all flags in the
given group. For every signed block map $B$ between two flags and corresponding
absolute type A permutation $a$ as in `TitsUnitaryRange`, it asserts equality of
the last cuts and existence of a `GenericIntertwining.Lift` with matrix $N(a)$
and action `Acts`. Thus conjugation from the source to the target sends $(x,y)$
to $(B\cdot x,y)$ in these coordinates. A sign change reads the reflected block,
so `BlockMap.act` uses the pinned inverse transpose with the nonidentity
$F$-automorphism of $E$. The equality of the last cuts identifies the residual
unitary groups in the formula.
