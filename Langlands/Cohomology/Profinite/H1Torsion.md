# Continuous first cohomology and torsion coinvariants

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.1.11, p. 139,
identifies $H^1(k,P)$ with the torsion part of the Frobenius coinvariants
of the geometric points. The use of torsion **in the quotient** matters
when the component group contains a lattice.

`H1EvalTorsionStatement` gives the underlying assertion about continuous
cohomology. Let $G$ be a compact topological group and $\sigma$ an
`IsZHatGenerator`. Its powers are dense and for each $n>0$ it maps to $1$
under some homomorphism to $\mathbf Z/n$ with open kernel. Let $A$ be a
smooth representation over a commutative ring, written additively. Set
$A_\sigma=A/(\sigma-1)A$. For $a\in A$, the statement relates three conditions.

1. Some continuous one-cocycle takes value $a$ at $\sigma$.
2. `HasVanishingNorm` holds, meaning $N_n a=\sum_{i=0}^{n-1}\sigma^i a=0$
   for some positive $n$.
3. The image of $a$ in $A_\sigma$ has finite additive order.

It also states that the image of `H1Eval A σ` is exactly the subgroup of
finite-order elements in $A_\sigma$. Together with `H1Eval_injective` from
`Langlands.Cohomology.Profinite.Dimension.Procyclic` this identifies continuous
$H^1(G,A)$ with that subgroup. The same module gives surjectivity onto all
coinvariants when $A$ itself is torsion.

The norm criterion comes from the cocycle identity evaluated at $\sigma^n$.
A continuous cocycle with discrete coefficients vanishes on an open subgroup,
which contains a positive power of $\sigma$. Conversely, if $N_n a=0$ then
$\sigma^n a=a$, and the successive partial sums give the cocycle on residues
modulo $n$, pulled back to $G$. The derived torsion criterion follows since
$N_n a$ has class $n[a]$. In the reverse direction, write
$m a=(\sigma-1)b$ with $m>0$ and choose a common positive period $r$ of $a,b$
using smoothness and compactness. Then $N_{mr}a=mN_r a=(\sigma^r-1)b=0$.
