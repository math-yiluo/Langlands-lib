# A smooth quotient detected on affine tests

`Langlands.GroupScheme.AffineTorusQuotientStatement` gives a criterion for
the smooth quotient used in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, §3.9, pp. 51–52. It is a general consequence of representability
and faithfully flat descent.

Let \(R\) be a nonzero commutative ring, \(Q\hookrightarrow X\) an
injection of abelian groups, and \(D\) the diagonalizable group construction
over \(R\). Take affine group schemes \(H,G\) over \(R\) with \(H\) smooth.
Suppose there are natural homomorphisms on affine tests
\[
 H\xrightarrow{i}G\xrightarrow{p}D(Q),\qquad D(X)\xrightarrow{s}G
\]
with \(i\) injective and its image equal to the kernel of \(p\) on every
affine test. Suppose also that \(p\circ s\) is restriction to \(Q\).

The statement gives group scheme morphisms inducing all three maps.
The first is a monomorphism on underlying schemes over the base, and
its image is the kernel of the second on every scheme test. The second
is smooth and surjective. The composite from \(D(X)\) is the canonical
restriction morphism. In the application \(X\) is the character lattice
and \(Q\) the root lattice, so the diagonalizable groups are split tori.
