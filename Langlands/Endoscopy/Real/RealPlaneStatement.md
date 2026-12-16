# The angular weights of real orthogonal Weil planes

`RealPlaneStatement` is a derived classification of the irreducible orthogonal planes in the real parameter problem of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix E.1, pp. 195–196 (`agikms-2410-13504-v3-pdf`). It uses the concrete induction model of `Langlands.Weil.ArchimedeanRepresentation`. It requires complex irreducibility, a nondegenerate invariant symmetric complex bilinear form, dimension two and continuous orbit maps. It asserts that there is a unique positive integer $k$ for which the representation is equivalent to the induction of
$$
\eta_k(z)=(z/\bar z)^k.
$$
Here $k$ is **half** the angular weight. Indeed `planeData` realizes `planeCharacter k` in `Langlands.LocalFactor.Archimedean.ComplexCharacterData` with weight $2k$ and exponent zero, using $z\bar z=\lVert z\rVert^2$. The lift $j$ acts by interchanging the two coordinates since $\eta_k(-1)=1$. Choosing a positive index selects one of the two conjugate characters. The assertion concerns the isomorphism class, without a choice of preferred intertwiner.

## Results proved here

`OrthogonalSection.continuous_apply` transports continuity from the matrix realization in `IsL` to the action on a vector in the orthogonal space by the formula for a matrix acting in the chosen basis. `OrthogonalBlocks.continuous_apply` inserts a vector in a single block, transports it by the inverse block coordinates, acts, and projects back. All coordinate changes are continuous by finite dimension.

`exists_eigencharacter` turns the scalars of a fixed complex eigenvector into a continuous character by multiplicativity and evaluation at a nonzero coordinate. In the basis from `exists_j_swap_basis`, the relation $zj=j\bar z$ shows that the other character is the conjugate pullback. The square of $j$ acts trivially. `plane_eigencharacters` proves the two characters are inverse by pairing the basis vectors. If the first vector pairs nontrivially with itself, its eigenvalues square to one, so its character is trivial since every complex unit is a square. Otherwise the cross pairing is nonzero, forcing the product of the two characters to equal one.

`even_angular_weight` first applies `Langlands.HarmonicAnalysis.exists_zpow_of_continuous_circle_mul` to the circle restriction. Evaluation at $-1$ gives an even power $2k$ with $k\in\mathbb Z$. For $z=t^2$ the equality $\eta(\bar t)=\eta(t)^{-1}$ gives $\eta(z)=\eta(t/\bar t)$. Applying the circle formula to $t/\bar t$ yields the claimed signed power of $z/\bar z$.

The equivalence with the induced model and uniqueness of the positive index are the content of the statement. `RealPlaneStatement.weights` deduces conditionally that the planes in a multiplicity-free orthogonal block decomposition of an actual real L-parameter have distinct positive indices. If two indices agree, the two equivalences to the same model give an isomorphism between the blocks.
