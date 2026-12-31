# The determinant-one realization of the complex special orthogonal group

The trace comparison for parabolic induction uses a real reductive group with connected real points. For the split form in dimension $2m+2$, `specialComplex m` embeds the special orthogonal group into the full orthogonal hull. The auxiliary realization `specialFull m` keeps the group, embedding and involution and adds the polynomial equation

$$\operatorname{Re}(\det X)-1=0.$$

To see polynomiality, take the subring of complex-valued functions on matrices whose two real components are polynomial. It contains the matrix entries by real linearity of their components, hence the determinant by the permutation expansion. On isometries the determinant is $1$ or $-1$ by `det_cases`, so the augmented equations cut out exactly the special orthogonal group.

The Gram matrix is symmetric by `evenGram_eq` and reversal of the indices. For any invertible complex symmetric Gram matrix, `Langlands.QuadraticForm.component_matrixIsometries` identifies the proper isometries with the identity component of the matrix isometry space. The proof transfers preconnectedness through the inducing map from the subgroup to matrices. The embedding now fills its hull, and a polynomial vanishing on the identity component vanishes throughout. This proves `specialFull_connected`.

`evenFullBorel` copies the split subspace and regular element of the original `evenBorel` pair. The resulting normalized induction agrees by definition with `evenPrincipalSeries`, as recorded in `evenPrincipalSeries_eq_fullBorel`. Thus changing the hull supplies the connectedness hypothesis while keeping the same representations, including in dimension two.
