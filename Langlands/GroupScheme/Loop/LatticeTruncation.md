# Finite windows for bounded disc submodules

`Langlands.GroupScheme.Loop.LatticeTruncationStatement` states four facts
about truncation. Let $A$ be any commutative ring, $D=A[[t]]^r$, and let
$L$ be an $A[[t]]$-submodule of $A((t))^r$. At bound $N$ the inequalities
are $t^N D\subseteq L\subseteq t^{-N}D$. The coefficients in degrees
$-N,\ldots,N-1$ identify $t^{-N}D/t^ND$ with the columns indexed by
`Lattice.Index r N`. The matrix `Lattice.shift r N A` sends a coordinate
vector to the next higher degree in the same column and kills the top degree.

1. The image `Lattice.truncate N L` of a bounded submodule is shift-stable.
2. Each shift-stable $A$-submodule is the truncation of a unique disc
   submodule satisfying the bounds.
3. For any coefficient map $A\to B$ in the given universe, taking the
   $B[[t]]$-span of coefficient images preserves the bounds. Its truncation
   is the $B$-span of the coefficient images of the original truncation.
4. Inside bound $N+1$, bound $N$ is equivalent to containing the full
   coordinate block of degree $N$ and being contained in the coordinate
   span omitting degree $-N-1$.

This statement imposes no projectivity condition. The inverse construction
is motivated by taking the preimage under the window map. On the window
the power series action factors through polynomials modulo $t^{2N}$,
which explains the single shift condition and the use of ordinary spans
in base change. The two extreme blocks describe the difference between
successive pairs of bounds, also for $N=0$.

This is a derived algebraic step toward the bounded stages in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §3.1, p. 39. The general-ring coefficient description here uses
the definitions of `Langlands.GroupScheme.Loop.Lattice`. This file states
the correspondence and does not prove it.
