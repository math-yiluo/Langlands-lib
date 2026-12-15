# Integral descent along the period extension

Let $J/\mathbb Q_p$ be the unramified extension of degree $r$ in a
`FrobeniusExtension`, with arithmetic Frobenius $\sigma$ and integers $O$.
`integerFrob` is its action on $O$. In $J\otimes_{\mathbb Q}A$ for a
rational algebra $A$, `periodOrder_le` proves $M\subseteq N$ for two
$O$-submodules if $M$ is stable under coefficient Frobenius and every
vector in $M$ coming from $\mathbb Q_p\otimes_{\mathbb Q}A$ belongs to $N$.
This comparison is derived for the integral orders of the Harris lattice
and the matrix test.

The proof uses the residue congruence for geometric Frobenius inverse in
`KottwitzFrobeniusOrbits`. The residue field has $p^r$ elements, so for
$0<m<r$ the map $u\mapsto u^{p^m}$ cannot fix every residue unit. Lifting
a moved unit gives $a\in O$ with $a-\sigma^m(a)$ invertible.

For an additive $\sigma$-semilinear map $F$ with $F^r=1$, the sum of the
first $r$ iterates of $x\in M$ is fixed. Suppose all fixed vectors in $M$
belong to $N$. Starting with that sum, consider any relation
$\sum_{i=0}^m c_i F^i(x)\in N$ valid on $M$ with $c_0$ a unit. Evaluate
at $ax$ and subtract $\sigma^m(a)$ times the original relation. This
removes the last summand and multiplies the constant coefficient by a
unit. Induction proves the inclusion in `le_of_period_fixed`. For
coefficient Frobenius, flatness over the rationals identifies the fixed
vectors with the image of the base tensors via `rTensor_mem_range_of_fixed`.
