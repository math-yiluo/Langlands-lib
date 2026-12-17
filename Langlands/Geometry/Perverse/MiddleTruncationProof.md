# Middle truncation over finite fields and their algebraic closures

`Langlands.Geometry.Perverse.middleTruncation` proves
`MiddleTruncationStatement` of `Langlands.Geometry.Perverse.Basic`. Let $F$
be a finite field or an algebraic closure of a finite field, $\ell$ a prime
different from its characteristic, and $X$ of finite type over $F$. Then every
bounded constructible complex $K$ on $X$ and every integer $n$ admit a
distinguished triangle $A\to K\to B\to A[1]$ with $A$ in `le ℓ X n` and $B$ in
`ge ℓ X (n + 1)`. The upper bound `le` is the support condition on
dimensions of closures of points with nonzero geometric stalk cohomology, and
`ge` is the right orthogonal of `le`. No separatedness is assumed on $X$.

The proof is `smoothReduction smoothOrthogonality`: the module proves the
hypothesis `SmoothOrthogonalityStatement` that
`Langlands.Geometry.Perverse.smoothReduction` keeps.

## Orthogonality on a smooth affine

`smoothOrthogonality` proves `SmoothOrthogonalityStatement`. Let $X$ be an
irreducible affine scheme, smooth of relative dimension $d$ and of finite type
over $F$, let $M$ be locally free, and let $A$ be in `le ℓ X (d - 1)`. The
field $F$ is perfect and of prime characteristic in both cases of
`IsFiniteOrGeometric`: a finite field is perfect, an algebraically closed
field is perfect, and an algebraic closure of a finite field $k$ has the
characteristic of $k$ (`Algebra.ringChar_eq`). The structure morphism of the
affine scheme $X$ over $\operatorname{Spec}F$ is separated, so $X$ fits the
duality statements, which are stated over `Over (Spec F)`.

Write $B=M[0]$ (`lisseSingle`) and $D$ for its Verdier dual. By
`lisseVerdierDual`, $D$ is isomorphic to a module placed in degree $-2d$, so
it has ordinary degrees at most $-2d$, and there is a bijection
$$
\operatorname{Hom}(A,B)\simeq\operatorname{Hom}(D\otimes A,\omega_X).
$$
Smoothness gives $\dim X\le d$
(`topologicalKrullDim_le_of_smoothOfRelativeDimension`), and
$-2d+(d-1)=-d-1<-d$. So `dualizingVanishing` with $b=-2d$ and $n=d-1$ says
that every map $D\otimes A\to\omega_X$ is zero. The bijection sends a given
map $A\to B$ and the zero map to zero, so by injectivity the given map is
zero. This is a statement about the underlying morphism in the ambient
derived category, as `SmoothOrthogonalityStatement` requires.

## The helper for the t-structure

`hasMiddleCut` restates the conclusion with the integer quantified before the
complex: for $F$, $\ell$ and $X$ as above and each integer $n$ it gives
`HasMiddleCut ℓ X n` of `Langlands.Geometry.Perverse.TStructure`. At $n=0$
this is the cut that `MiddleStructureStatement` takes as its hypothesis.
