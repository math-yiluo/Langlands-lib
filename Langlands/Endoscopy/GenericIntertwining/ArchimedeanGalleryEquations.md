# From a gallery to the original Whittaker equations

This is an internal form of the archimedean reduction for AGIKMS, Theorem 1.8.1, §§2.1–2.3. The crossed directions of the real split part can be finer than the block inversion indices. The reduction separates the comparison on each crossing, the identification of the products within each block inversion, and the cancellation on the set of inversions.

## Starting at the identity

`CompactLabel.baseLabel S` has parabolic pair $S$ and representative $1$. The ratio from this label to $j$ is the original lift $w=a_j$, by equality of representatives. `DirectionSystem.atLabel` transports the meromorphic family along this equality. Its coefficient is $\sigma$ and its parameter space is the split dual of $S$. `atLabel_comparison` transports the corresponding `JacquetComparison`.

If $S$ is minimal then so is every compact label. Indeed, pull a self-adjoint Lie element centralizing the split part back by the adjoint action of the inverse representative. Compactness preserves the adjoint involution, and the split equivalence is conjugation. Minimality puts the pullback in the original split part, so the given element belongs to the target split part. `WallComparisons.atLabel` now applies [the gallery result](ArchimedeanGalleryTargets.md) at imaginary $t$ for irreducible unitary $\sigma$. It uses `CuspidalJacquetExistence`, a nonzero continuous inducing form, generic cells with the indicated same-chamber translations, and the wall comparisons for the given system of normalized integrals.

## Grouping and cancelling the factors

`InversionFibers s r b W` gives a map from the elements of the finite set $s$ of crossed directions to the block inversions $b$. For each $i\in b$ it requires
$$\prod_{\alpha\in s,\ f(\alpha)=i} r(\alpha)=W(i).$$
`InversionFibers.product` groups the finite product by this map and writes the result over a list enumerating $b$ once. A fiber can be empty if its weight is one.

Given the gallery comparison at the original lift, `DirectionSystem.classical` takes the signed inversions and `ClassicalTable.weight`, with stability of the table. `DirectionSystem.twisted` takes the permutation inversions, the weights $W(j,i)/W(i,j)$ and the symmetry $W(\operatorname{rev}(p(j)),\operatorname{rev}(p(i)))=W(i,j)$ for $i\ne j$. Both apply [the regular-value cancellation](ArchimedeanRegularComparison.md) to the specified entire Jacquet families using uniqueness. They conclude $\Omega_w(wt)\circ N(t)=\Omega(t)$.

In the determinant-minus-one branch `DirectionSystem.exceptional` uses a label $k$ above the starting chamber with lift $\epsilon$ carrying the parabolic. From the translation of cells, `TranslatedCells.left_entire` gives the source family $\Omega_\epsilon(\epsilon t)\circ L(\epsilon)$, since the ratio representative is $\epsilon\cdot 1^{-1}$. The same signed cancellation gives
$$\Omega_w(wt)\circ N(t)=\Omega_\epsilon(\epsilon t)\circ L(\epsilon).$$
Here the family on the right lives on the induction for $k$, evaluated after translation. Identification of the inversion fibers, stability, and the local comparisons are hypotheses of these reductions.
