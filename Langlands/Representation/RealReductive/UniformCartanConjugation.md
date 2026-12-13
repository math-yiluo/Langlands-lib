# Uniform conjugation near a Cartan subgroup

`RealReductiveGroup.exists_nhds_conj_cartanSlice` fixes a Cartan subalgebra
$\mathfrak t$, a sorted weight basis, a number $\delta>0$ and a neighborhood
$W$ of zero in $\mathfrak t$. It gives a neighborhood $U$ of the identity
that works for every $g$ fixing $\mathfrak t$ pointwise under the adjoint
representation and satisfying
$$
  |1-z_i|\ge\delta(1+|z_i|)
$$
for each negative weight index, with $z_i$ the adjoint eigenvalue of $g$.
For each $u\in U$, the element $gu$ is conjugate to $g\exp y$ for some
$y\in W$.

## Proof

The construction solves the linear equation in `UniformCartanProduct` by
working one weight at a time. In an $\mathfrak{sl}_2$ triple for a positive
root, the two root vectors are adjoint eigenvectors because the root spaces
have dimension one. Their bracket is a nonzero fixed Cartan vector, so the
two eigenvalues multiply to one. Multiplying the separation inequality for
the opposite root by the modulus of the positive root eigenvalue gives the
same separation for the positive root.

`cartanSliceRealDiagonal` takes a list of complex coefficients to a real
endomorphism. It embeds the input in the complexified Lie algebra in chart
coordinates, applies the diagonal matrix in the sorted basis and extracts
the real part after transport back. This gives a real-linear map of the
coefficient space even when a diagonal matrix does not preserve the real
form. The real-part map intertwines the adjoint actions and maps the
complexified Cartan into $\mathfrak t$, as seen on pure tensors.

Let $P$ come from the indicator $p$ of the zero weights. Its image lies in
$\mathfrak t$. For $L$ use coefficients $a_i=0$ on the zero weights and
$a_i=z_i/(1-z_i)$ elsewhere. The identity $(a_i+1-p_i)z_i=a_i$ gives
$\operatorname{Ad}(g^{-1})L=L+1-P$ after taking real parts. Separation
bounds every $|a_i|$ by $\delta^{-1}$. The closed ball of such coefficients
is compact and its image under the real-linear map is compact as well.
Apply `exists_nhds_conj_exp_of_compact` to this family and the inverse image
of $W$ under $P$ viewed as a map into $\mathfrak t$.
