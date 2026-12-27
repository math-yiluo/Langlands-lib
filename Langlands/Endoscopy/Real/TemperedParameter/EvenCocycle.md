# The residual even orthogonal cocycle in antidiagonal coordinates

`evenCocycle` converts a representative `φ : StandardParameter (evenStandard m η)` to a `ResidualCocycle` in the matrices of `GenericIntertwining.ClassicalAdjoint`. Here the rank is $m+1$, including one, and `η = true` selects the nonsplit group. The calculation reconciles the two Library models of the dual group and its diagram action. It uses no identification of representations with parameters.

## The basis

`EvenCoordinates.coords` uses `EvenMonomial.toSplit` to replace the middle plane $\langle 2,-2\rangle$ by the two coordinates $x+y,x-y$. The equivalence [`MatrixModel.Comparison.coordEquiv`](../../Classical/EvenOrthogonalLeviProof.md), written `axis` with target `Fin (2 * (m+1))`, then numbers all the coordinates by `EvenOrthogonal.position`. The partners occupy reversed positions, with the new middle pair at $m,m+1$ in zero-based indexing. Consequently the pairing is $u^t B v$ for the standard antidiagonal $B$. In `pairing_coords` the proof reindexes the dot product by `axis` and uses `EvenMonomial.pairing_eq`.

The matrix $C$ of `changeGL` takes vectors in `orthogonalBasis` coordinates to these new coordinates. `mat` sends an orthogonal transformation $q$ to $C\,\mathrm{orthogonalGL}(q)\,C^{-1}$. Evaluating on vectors and then on pairs of coordinate vectors gives `mat_isometry`. Conjugation preserves determinant, and the determinant of the linear transformation agrees with that of its matrix by `LinearMap.det_toLin`. Thus the special subgroup lands in `ClassicalAdjoint.group .even (m+1)`.

## The action and the matrix coordinate

The component reflection negates $y$, interchanging $x+y$ and $x-y$. `epsilon_apply` computes its permutation matrix $S$, and `epsilon_conj` identifies conjugation by $S$ with `twistGroup .orthogonal` by summing against its entries. The discriminant character is trivial on the complex Weil group. Its value on $j$ is $-1$ precisely in the nonsplit case, by `realDiscriminant_j`.

Write $b(w)=1$ on the nonidentity coset in the nonsplit case and $b(w)=0$ elsewhere. If $A(w)$ is the standard Weil image, `left_eq` gives the matrix coordinate

$$
L(w)=C A(w) C^{-1} (S^{b(w)})^{-1}.
$$

The section's projection and multiplication in the semidirect product give $L(wv)=L(w)S^{b(w)}L(v)S^{-b(w)}$. This is `left_cocycle` with the split or orthogonal twist as appropriate. The extraction formula is continuous in the standard matrix and the discrete coset variable. The image of the compact closure of the standard image times the two-element coset space is compact and contains the range of $L$. This proves boundedness in the general linear group.
