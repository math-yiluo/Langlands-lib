# Cyclic eigenbases and inverse weights

The conductor in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§§3.7.4–5, p. 47, counts the codimension of the inertia fixed space. The
following linear algebra computes the exponent contributed by this codimension
in a determinant on a tame cover.

For a linear endomorphism $f$ of a vector space $V$ over a field $K$,
`CyclicEigenbasis ι f ζ e` consists of a basis $(v_i)$ indexed by $ι$ and
weights $0\le j_i<e$ with $f(v_i)=(\zeta^{j_i})^{-1}v_i$. The inverse is
chosen so that the vector $u^{j_i}v_i$ is fixed under the combined action of
$f$ and the rotation $u\mapsto \zeta u$ for primitive $\zeta$ of order $e$.

`nonempty` constructs such a basis with any given finite basis index if $K$
is algebraically closed, $e$ is nonzero in $K$, $\zeta$ is primitive of order
$e$ and $f^e=1$. Indeed $X^e-1$ is separable, so its annihilation of $f$
implies semisimplicity. The eigenspaces span, and choosing a basis from their
union reduces the construction to expressing the inverse of each eigenvalue
as a power of $\zeta$.

For a finite basis and primitive $\zeta$, `card_moving` proves that the number
of nonzero weights equals $c=\dim_K V-\dim_K V^f$. It identifies the fixed
space with the span of the zero-weight basis vectors by taking coordinates.

Suppose also that $B:V\to V^*$ is a linear isomorphism with
$B(fx)(fy)=B(x)(y)$. Expanding the nonzero determinant of its matrix in the
basis and its dual gives a permutation $\sigma$ for which
$B(v_i)(v_{\sigma(i)})\ne 0$ for every $i$. Invariance implies that
$e$ divides $j_i+j_{\sigma(i)}$. The sum is zero for $j_i=0$ and equals $e$
otherwise. Summing proves `twice_sum_weight`, namely $2\sum_i j_i=ec$.
Symmetry of $B$ is unnecessary.

Finally `det_scaled_sq` multiplies a square matrix $A$ over any commutative
ring on the left by the diagonal matrix with entries $u^{j_i}$. Multiplying
determinants and applying the weight identity gives
\[
  \det(u^{j_i}A_{ij})^2=(u^e)^c\det(A)^2.
\]
