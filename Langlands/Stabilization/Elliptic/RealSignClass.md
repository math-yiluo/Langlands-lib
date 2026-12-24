# The real sign cocycle

Let $K$ be a field of characteristic zero equipped with an isomorphism to $\mathbb R$, and $M$ its algebraic closure. The degree computation in `FieldTheory.RealAlgebraicClosure` gives $|\mathrm{Gal}(M/K)|=2$. Write $s$ for the nonidentity element. The cocycle `RealSign.signCocycle` is the normalized multiplicative two-cocycle with value $-1$ at $(s,s)$ and $1$ elsewhere. It uses only the order of the group. This choice is motivated by the evaluation at $-1$ in `HasInfiniteTorusValue`.

`RealSign.isTateClass` proves the Tate–Nakayama hypotheses on every subgroup. The first cohomology vanishes by relative Hilbert 90 over the fixed field. For a trivial subgroup the positive-degree cohomology vanishes. For a subgroup of order two we use the following explicit computation.

In additive notation for an arbitrary coefficient module, the cocycle equation implies that $b(s,s)+b(1,1)$ is fixed by $s$. Its being a norm $sx+x$ is equivalent to the vanishing of $[b]$. Indeed, the coboundary of a cochain $c$ gives this sum with $x=c(s)$, and conversely we may take $c(1)=b(1,1)$ and $c(s)=x$. The equations for pairs involving the identity follow from the cocycle equation.

In $M^\times$, a square root of any invariant unit is fixed or negated by $s$, so its norm is that unit or its negative. Also $-1$ cannot be a norm. Otherwise the norm of a square root of its preimage would be an element of $K$ squaring to $-1$. Thus the sign class has order two and generates the second cohomology, including after restriction to any subgroup of order two.
