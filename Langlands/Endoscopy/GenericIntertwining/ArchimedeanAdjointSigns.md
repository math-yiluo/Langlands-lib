# The Tits correction on the inducing representation

The source-side correction in the normalized product uses the action of a split central cocharacter at $-1$. This module derives the group equation and its scalar from tests on signed coordinate blocks. It combines the `ClassicalAdjointWeights` description of the torus, the lattice generation theorem in `ClassicalCentralBlocksProof` and the monomial multiplication theorem in `TitsMatrixProof`.

## Reading the parameter

Assume that the Levi $L$ is standard, the diagram twist fits $L$, the component character squares to one and the initial weights of the path belong to `positiveWeights L`. For a nonzero coordinate on the split centre, `Parameter.toClassical_blockDet` computes the torus character on the signed block as the determinant of the corresponding submatrix of the Weil parameter in the nonunitary twists. Here the unitary twist refers to the diagram action of a unitary group. Conjugating the finite representation by the supplied equivalence with a coordinate space identifies its action with matrix multiplication. Invariance of the determinant under conjugation gives the formula.

`Parameter.realBlockSign` reads the determinant at $j$ in the split and orthogonal cases. For a real unitary group it reads the restriction to the complex Weil group at $-1 = j^2$. The theorem `Parameter.toClassical_realBlockSign` uses the unitary block comparison in this last case.

## Generating the correcting element

`ArchimedeanClassical.BlockAction F σ L s` requires, for each nonzero signed block, an element of the inducing subgroup with the prescribed matrix at $-1$ acting by the scalar $s_i$. This is a hypothesis about the actual inducing representation. The subgroup can be smaller than the entire matrix Levi.

Assume `F.Faithful`, so the matrix reading is injective, sends the identity to the identity and preserves products. For a lattice character $τ$ with values in the complex units agreeing with the tested scalars on the nonzero blocks, the lattice elements for which the matrix and the action can be realized simultaneously form an additive subgroup. Multiplication gives addition and inversion gives negation. The zero signed blocks require only the identity. By `CentralBlocks.generate` this subgroup contains the split centre, proving `BlockAction.split`.

`BlockAction.correction` also assumes that the matrix field has characteristic zero, that $p,q$ are valid signed permutations for the type $k$, and that **the integral defect belongs to the split central lattice of $L$**. Precisely, the input includes `x : L.splitCenter` with `x.val = defect k p q`. Centrality after evaluation at $-1$ alone would not justify applying the generation result to this lattice element.

Suppose that $a,b,w$ have the specified monomial matrices for $p,q,q\circ p$, respectively. Applying `BlockAction.split` to $x$ gives an element $m$ of the inducing subgroup realizing $x(-1)$ and acting by $τ(x)$. Then `ClassicalTits.matrixProduct` and faithfulness give $ba=wm$. Taking $z=m^{-1}$ gives $w=baz$ and $σ(z^{-1})=τ(x)\,\mathrm{id}$ in the convention of the smooth product.
