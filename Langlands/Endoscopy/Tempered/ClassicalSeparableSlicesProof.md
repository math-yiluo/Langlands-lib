# Regular slices after choosing the orbital measures

`Langlands.Endoscopy.Tempered.classicalSeparableSlices` proves
`ClassicalSeparableSlicesStatement`. It combines the two classical
centralizer constructions with the separable row normalization for the
orbital comparison in [AGIKMS, Appendix D.4](https://arxiv.org/abs/2410.13504v3),
pp. 188–189.

Take the commutators and centralizer coordinates of
`classicalDiscriminantSlices`. The proof uses the same argument for both
matrix models. The scalar functional after matrix trace is the identity
for the orthogonal model and half field trace for the unitary model.
Multiplying by $c$ preserves nondegeneracy. Cyclicity gives symmetry of
the pairing and skewness of the commutator. With the matrix inclusion,
the group representation by units and the given exponential chart, these
are precisely the pairing and action properties used by `separableRow`.

Fix a chart, character, pairing scalar and row $A$ with representatives
$X_j$ annihilated by separable polynomials. Write $d_j=[X_j,-]$ on the
Lie algebra and let $D_j$ be the determinant of the endomorphism it
induces on the quotient by $\ker d_j$. The theorem `separableRow` gives
$D_j\ne 0$ and positive mass factors $a_j$. The factors are chosen before
the character germ, the contraction parameter $s$, the weights $w$ and
the coefficients $\Delta$. Multiplying the original quotient measure
by $a_j$ gives a term of self-dual mass one with the same representative.

Now take the germ and the other data satisfying the hypotheses of
`MatrixSeparableData`, including the covering of the invariant fiber
and the lattice and frame mass conditions at the regular representatives
$x_r$. Whenever
$$
x_r\in\overline{\{(s^2)^k\cdot(g^{-1}\cdot X_j)
                  \mid k\in\mathbb N,\ g\in G\}},
$$
the assumed weight formula is
$$
w_j=\Delta(r)\sqrt{|D_j|_F}\,a_j,
$$
where $|\cdot|_F$ is the residue-normalized absolute value. Give the
normalized terms weights $w_j/a_j$. The representatives still satisfy
the same fiber and incidence conditions, and cancellation yields the
weight formula required by `classicalDiscriminantSlices`.

The resulting regular slices transfer to `A.withWeights w`.
Indeed, `SeparableRow.scale` gives the normalized slice volume as
$a_j$ times the original volume at every dilation. `SeparableRow.transfer`
uses this equality and $(w_j/a_j)a_j=w_j$ to preserve the weighted
slice identity.
