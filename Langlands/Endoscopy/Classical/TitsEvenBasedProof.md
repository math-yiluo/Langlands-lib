# Based transporters in even orthogonal groups

`Even.based` proves `Even.BasedStatement` by applying `based_of_geometry`
to `geometry`, `fullGeometry`, `classifies` and `fullClassifies`.
The conventions and the interpretation of the representatives in AGIKMS
§1.7 are those of [TitsEvenBased](TitsEvenBased.md). The argument below is
a matrix proof of the refinement from Levi transporters to pair transporters.

## The monomial representatives

Write $\bar i$ for the reversed coordinate and $\lambda_i(x)$ for the
exponent at $i$ of a cocharacter $x$. Let $l$ be the source level. The
cocharacter $l$ belongs to the split center. Evaluating it at $2$ and
commuting the result past a connected Levi element $g$ shows that
$g_{ij}\ne 0$ implies $\lambda_i(l)=\lambda_j(l)$ in the split reading.
Here powers of $2$ with integer exponents remain distinct by the embedding
of the rationals in the coefficient field (`same_level`).

For $i<j$ with $\bar i\ne j$, the difference $\lambda_i-\lambda_j$
is given by pairing with a positive type D coroot. If the two levels
agree, this is a positive Levi coroot. A relative signed permutation $a$
takes it to a positive coroot. Pairing the image with the height vector
$(n,n-1,\ldots,1)$ gives $a(i)<a(j)$, since the exponents of this
vector strictly decrease along the split coordinates (`ordered`).

Conjugation by the specified matrix of $a$ permutes the zero entries by
this same permutation of rows and columns. In particular it preserves
diagonality in both directions. The order argument gives the upper
triangular test in both directions away from the antidiagonal. The
diagonal entries of the invertible upper triangular matrix are nonzero,
and those of its conjugate are nonzero as well. For $j<\bar j$ the
isotropy equation
$$
  \sum_i X_{\bar i,j}X_{i,j}=0
$$
for the matrix being tested reduces to $2X_{jj}X_{\bar j,j}=0$.
Indeed, for each other pair one factor lies strictly below the diagonal
and off the antidiagonal. This forces the missing entry to vanish
(`upper_of_off_rev`). Thus the lift supplied by `Frame.Transport` is
based (`representative`).

## The connected Levi pair

The change of basis defining the reading is the one defining the
rational model's `sourceMatrix`, up to `Comparison.coordEquiv`.
Reversal corresponds to swapping the two members of a hyperbolic pair.
Inside the given extension $K$ take the splitting field of $X^2-d$.
The triangularity criterion and polar form identity of `sourceStatement`
hold there and pass to $K$ by the field embedding. The latter identity
gives column isotropy. The torus criterion of `pairNormalizerStatement`
identifies the diagonal test. In this way `tests` identifies upper and
diagonal elements of the special group with the rational standard
Borel $B$ and torus $T$, respectively.

Let $P=MN$ be the standard special parabolic. The standard flag
comparisons give $B\le P$ and $T\le M$. In the flag basis, $N$ is
upper unipotent and preserves all initial spaces. The possible wing
change of basis preserves the common initial spaces of dimensions up
to $m$, so $N\le B$ (`radical`). Factoring each element of $B$ in $P$
now gives $B=(M\cap B)N$. Any element of $M$ preserving the Levi pair
normalizes $T$ and $M\cap B$, and already normalizes $N$. It therefore
normalizes $B$. In the rational model the normalizer of this ambient
pair intersects the special group in $T$ by `pairNormalizerStatement`.
This proves `rigidity`. In the full group the connected part of the
prescribed Levi has exactly the same matrix test as the special Levi
for `stableFlag`, so the argument applies there too.

## Factorization

`weyl` uses the connected Levi classification to write a transporter
as the prescribed lift times an element of the connected source Levi.
Cancelling the based lift reduces the pair condition to preservation of
the source pair by that element. Rigidity forces it to be diagonal.
Conversely, diagonal conjugation preserves all zero entries, hence
preserves the pair. Uniqueness of the signed action follows from the
original Levi classification.
