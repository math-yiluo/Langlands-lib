# Proof of compatibility with operations

`localWDOperations` proves [LocalWDOperationsStatement](LocalWDOperations.md) by combining five comparisons on classes. Write $r(w)$ for the value of a representative $\varphi$ on the graph of the geometric diagonal, $R(z)$ for its value on the upper unipotent of the Deligne factor, and $N=R'(0)$. The diagonal uses the positive square root of $q^{-d(w)}$, with $d$ taking geometric Frobenius to one. [LocalWeilDeligne](LocalWeilDeligne.md) transports matrices to lifted coordinate spaces, so the pair comparisons must also respect these identifications.

## Dual, scalar twist and character line

Inversion on the upper unipotent replaces $z$ by $-z$. The inverse-transpose parameter therefore has root action $R(-z)^t$. The chain rule and uniqueness of the entrywise derivatives give $-N^t$ in `deligneMonodromy_dualL`. The bilinear dot product, transported across `ULift`, identifies coordinates with the complex linear dual. The transpose identity for this pairing moves $r(w)^{-t}$ to $r(w^{-1})$ on the second variable and moves $-N^t$ to $-N$. This proves both intertwining conditions in `localWDPairDualEquiv`.

The twist by $\chi$ multiplies $r(w)$ by $\chi(w)$. On the upper unipotent the scalar is $\chi(1)=1$, so the derivative is unchanged. The identity on the lifted space gives `localWDPairTwistEquiv`. For the twist of the trivial line the derivative is zero, since the original root action is constant. The equivalence from $\mathbb C$ to the lifted coordinate space on `Fin 1` intertwines scalar multiplication by $\chi(w)$ and identifies the two zero operators. This supplies the representative and isomorphism in `localWDClass_character`.

## Determinant

`determinantLClass_apply` evaluates the determinant at any Deligne element because $\mathrm{SL}_2(\mathbb C)$ is perfect. Choosing the geometric diagonal makes that value $\det r(w)$. Transport to the lifted coordinate space is conjugation by a linear equivalence, which preserves the linear determinant. The determinant of `Matrix.toLin'` is the matrix determinant. Extensionality on $W$ then gives `localWDClass_determinant`.

## Tensor product

With a second representative having root action $S(z)$, the entries of the combined action are products of entries of $R(z)$ and $S(z)$ in the order specified by `finProdFinEquiv`. Both matrices are the identity at zero. The product rule gives

$$
N_{\varphi\otimes\psi}=N_\varphi\otimes 1+1\otimes N_\psi
$$

as a sum of reindexed Kronecker products in `deligneMonodromy_tensorL`.

`tensorCoords` uses the tensor product of the two lifted standard bases and reindexes by that same equivalence. The $(i,j)$ coordinate of the image of $x\otimes y$ is $x_i y_j$. To prove `tensorCoords_map` for matrices $A,B$, it suffices to compare the two maps on pure tensors. Expanding $(Ax)_i(By)_j$ and reindexing the matrix-vector sum for `tensorMatrix A B` both give $\sum_{a,b}A_{ia} B_{jb} x_a y_b$. Applying this identity to the two Weil matrices gives equivariance. Applying it to $(N_\varphi,1)$ and $(1,N_\psi)$ and adding gives the monodromy condition in `localWDPairTensorEquiv`.

Finally, quotient induction reduces the class identities to representatives. For dual and twist the displayed equivalences give the required equality of underlying classes directly. For tensor product the inverse of the constructed equivalence puts the two sides in the order of `localWDClass_tensor`.
