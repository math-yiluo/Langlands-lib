# The polynomial-Proj embedding of a hyperplane

For a field \(K\), let \(f=\sum_j c_j X_j\) be a linear form in \(n+2\) variables. The graded substitution `hyperplaneGradedRestriction c k` induces `hyperplaneEmbedding c k`, a closed immersion from the polynomial model of \(\mathbf P^n_K\) to that of \(\mathbf P^{n+1}_K\). The map commutes with the projections to \(\operatorname{Spec}K\). If \(c_k\ne 0\), `ProjectiveHyperplaneEmbeddingStatement` identifies its image with the projective vanishing locus of \(f\).

The proof uses surjectivity in each degree for the closed immersion. On each standard affine chart, the substitution is the identity on the constants, which proves compatibility with the structural maps. At the level of points, comap along the graded surjection gives homogeneous primes containing \((f)\). Extension along the same surjection recovers the source prime for each such relevant prime. The extension stays relevant because the substitution preserves positive degrees.

This describes the hyperplane as projective space of one smaller dimension, as used in the induction in [Serre, *Géométrie algébrique et géométrie analytique*, no. 16, Lemma 8](https://www.numdam.org/item/AIF_1956__6__1_0/).
