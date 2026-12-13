# Dominant lattice and decay of compressed coefficients

The rank in this module is $N=n+1$. The lattice coordinates are $m\in\mathbb N^{\mathrm{Fin}(n)}$. For $i\in\mathrm{Fin}(n)$ put $k=i+1$ and let $f_k$ have its first $k$ entries one and the rest zero. `exponent` forms $\lambda=\sum_i m_i f_{i+1}$. `coords` and `radial` are the homomorphisms giving the tuple of powers $\varpi^{\lambda_j}$ of the chosen uniformizer and its diagonal matrix $t(m)$. They use `Multiplicative` to express addition of lattice points. The all-singleton block shape `chamber` has upper triangular parabolic. The antitonicity lemma `antitone_sum_fund` and integrality of forward ratios imply weak contraction for every lattice point.

`integral` is the group of integral invertible matrices. `basis` produces arbitrarily small compact open principal subgroups $K$ normalized by this group, simultaneously satisfying the block Iwahori conditions for every shape. This uses the principal congruence basis, the block product bijection and the two conjugation lemmas in `Langlands.Group.GL.PrincipalLevelDominance`, following `Langlands.AllFieldBZ.Group.GL.BlockIwahoriBasis`.

`delta` is the singleton Levi modulus on the lattice. Its values $w_i$ on the generators are called `weight`. Multiplicativity in `delta_prod` and the cell formula give

$$
\mu(q(Kt(m)K))=\left(\prod_i w_i^{m_i}\right)^{-1}\mu(q(K)).
$$

The generator $t(e_i)$ also has shape `cut i` with two blocks of sizes $k,N-k$ and scalars $(\varpi,1)$. This pair is strictly contracting. The `pair` calculations adapt the two-block matrix and determinant formulas of `Langlands.Representation.Classification.ProductLeviChamberBoundProof`. `weight_eq` applies the volume formula twice to the same cell, once for each shape. Cancelling the finite positive volume of $q(K)$ identifies the two moduli. Thus $w_i=|\mathcal O_F/\mathfrak p|^{-k(N-k)}$ lies in $(0,1)$.

Under admissibility and the weak Jacquet bounds the two-block spectral estimate applies to each generator. For $s_i>\sqrt{w_i}$, `bound` applies `compressedLatticeCoefficientBound` with singleton factorization and weak contraction on the whole lattice. Increasing its intermediate rates to $s_i$ gives

$$
|\phi(\rho(t(m))v)|\leq C\prod_i s_i^{m_i}
$$

for $K$-fixed $v$ and $\phi$ in the representation and its dual. When $N=1$ the coordinate set is empty and the products equal one.
