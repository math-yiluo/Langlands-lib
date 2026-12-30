# The bracket on two weights of the unitary adjoint parameter

This is an internal application of the matrix model `ClassicalAdjoint` to the adjoint Weil action in AGIKMS, arXiv 2410.13504v3, Appendix A.6, p. 151. It gives the bracket required in `ArchimedeanWallHeisenbergBracket` on two constituents of a parameter with linear dual group and unitary diagram action.

Write $\xi_i$ for the restriction of the $i$th standard weight to the split center of the Levi. Suppose
$$
\xi_i-\xi_j=\xi_j-\xi_k=\beta,\qquad i\ne k.
$$
`WeilBracket.ofAdjoint` takes Weil equivalences of the plane induced from $\chi$ with the full constituent at $\beta$ and of the line of $\eta$ with the full constituent at $2\beta$. It constructs `WeilBracket χ η`. The variant `ofPresentations` uses singleton real presentations of continuous objects whose underlying representations are these constituents. It removes the zero-dimensional summand at the end of each list. For the weights of `Parameter.toClassical`, the constituent identifications are `Parameter.toClassical_V`.

In the linear dual Lie algebra every matrix supported at a weight comes from that constituent via `constituentRead`. If $P$ reads the plane in the given coordinates, the form is
$$
(v,w)\longmapsto [P(v),P(w)]_{ik},\qquad [X,Y]=XY-YX.
$$
Its bilinearity follows from matrix multiplication and it vanishes on the diagonal. The matrix units $E_{ij},E_{jk}$ have preimages in the plane and their commutator is $E_{ik}$. Thus the form is nonzero. Expanding vectors in the two coordinates shows it is nonzero on the ordered coordinate basis.

The product of two matrices of weight $\beta$ has weight $2\beta$, by adding the differences through the common summation index. The same support property holds for the commutator. The diagram map $X\mapsto -JX^{\mathsf T}J^{-1}$ preserves the commutator since transposition reverses the product. Conjugation by the cocycle value also preserves it. Consequently the bracket transforms by the action at $2\beta$, which is scalar by the given line equivalence. Reading the endpoint entry proves equivariance. This identifies the bracket independently of a choice of inducing map into the ambient real group. The two presentations and the weight identities remain hypotheses.
