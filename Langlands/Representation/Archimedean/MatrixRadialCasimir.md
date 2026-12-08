# Diagonal twisted evaluation of the trace Casimir

Let \(U=U(\mathfrak{gl}_n(\mathbf C))\), and write \(E_{ij}\) for the matrix units and for their images in \(U\). Conjugation by \(\operatorname{diag}(a_1,\ldots,a_n)\) multiplies \(E_{ij}\) by \(a_i/a_j\). With pairwise distinct, nonzero entries, the matrix units fixed by this conjugation are exactly \(E_{ii}\).

`MatrixRadialCasimirStatement` concerns a linear functional \(T\) on \(U\) satisfying \(T(E_{ij}v)=(a_i/a_j)T(vE_{ij})\) and an element \(z\) commuting with the matrix units. It evaluates \(T(\Omega z)\) for the trace Casimir \(\Omega=\sum_{i,j}E_{ij}E_{ji}\), the degree-two element `VermaCentral.gel n 2`. The diagonal terms give \(T(E_{ii}^2 z)\). Each ordered off-diagonal term gives \(\frac{a_i}{a_i-a_j}T((E_{ii}-E_{jj})z)\).

`matrixRadialCasimir` derives the off-diagonal formula by moving \(E_{ij}\) past the evaluation using the twist and past \(z\) using commutation. Subtracting the two orderings and applying the matrix-unit commutator gives \(E_{ii}-E_{jj}\). Solving these two linear relations and summing yields the formula. This calculation uses the matrix-unit commutator and the trace definition of the Casimir.
