# Comparing modules by the identity coset

For a Harish-Chandra pair module $X$, let $p:K\to I$ be a homomorphism to a
finite group with section $s$. The predicate `IsCosetProjection` says that an
idempotent $P$ commutes with the Lie algebra and $\ker p$, satisfies
$P k P=0$ for $p(k)\ne 1$, and gives a resolution of the identity
$$
\sum_{a\in I} s(a) P s(a)^{-1}=1.
$$
Here the compact elements act through the compact representation. The model
for these identities is projection onto the identity coordinate in
finite-index induction, as in `FiniteIndexInducedTrace`. The definition and
argument are algebraic and require neither an inner product nor a choice of
unitary globalization.

Suppose $P,Q$ are such projections for $X,Y$ with the same quotient and
section. Let $f:X\to Y$ and $g:Y\to X$ satisfy $gf=P$, $fg=Q$, $Qf=f$
and $Pg=g$. Assume $f$ intertwines the Lie algebra and $\ker p$.
`IsCosetProjection.isEquivalent` gives an equivalence of $X$ with $Y$.

The implementing map `cosetSum` is the sum of the translates of $f$ by
$s(a)$. Compact equivariance follows by reindexing the sum under left
multiplication. The difference between two representatives lies in the kernel
where $f$ intertwines. Compatibility of the Lie and compact actions makes
each translated map Lie equivariant, as the two adjoint actions cancel.
In the product of the sums for $g$ and $f$, off-diagonal terms vanish by
$Q k Q=0$, and diagonal terms sum to the identity by the resolution for $P$.
Reversing the roles gives the other inverse law.
