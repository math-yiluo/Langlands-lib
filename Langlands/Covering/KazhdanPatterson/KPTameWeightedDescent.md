# Relative block translations in the tame unit orbital integrand

This is the integrand calculation for the tame unit comparison in P. Mezo, *Matching of weighted orbital integrals for metaplectic correspondences*, Corollaries 1–4 and Lemma 2, pp. 485–487. It uses a simultaneous alignment of the topological torsion parts and works for primary blocks. It does not require a regularity hypothesis for this step.

Let $K$ be the integral subgroup of $G=\mathrm{GL}_{r+1}(F)$ for a nonarchimedean local field $F$ of characteristic zero. The predicate `IsOrbitalWeight` asks that $w:G\to\mathbf C$ be right $K$-invariant and vanish on each proper Levi obtained by grouping the chosen blocks into two nonempty parts. These are the two properties of the weight used here. The vanishing is the conclusion of Mezo's Lemma 2 for the usual weight.

Suppose $n$ is positive, odd, prime to the residue characteristic, and satisfies Mezo's Assumption 1 with the rank and twist. Suppose also that $F$ contains a primitive $n$-th root, and that the cover splits over $K$. Given an integral block diagonal $x$ with primary blocks, choose an index $i$. Represent scalars modulo the diagonal by tuples $b$ of $n$-th roots with $b_i=1$. The theorem `exists_weighted_translate` supplies one such tuple $a$ so that for all these weights, all $b$ and all $y\in G$,

$$
  1_K(y^{-1} b x y) w(y) =
  \begin{cases}
  \widetilde f^0(\widetilde y^{-1} x^* \widetilde y) w(y) & b=a,\\
  0 & b\ne a.
  \end{cases}
$$

Here $x^*$ is the corrected star map, $\widetilde y$ is the distinguished section and $\widetilde f^0$ is the unit defined using the splitting and the inverse coefficient character. The theorem concerns the raw integrands. It does not compare discriminants or choose quotient measures.

Write $x=su$ for the topological Jordan decomposition. Closedness of the Levi puts $s$ in the Levi. Closedness of the finite-dimensional polynomial algebra in $x$ puts $s$ in that algebra, since a sequence of powers converges to $s$. Restricting a polynomial to the blocks proves primarity of the blocks of $s$. Therefore a tuple $a$ exists with $as$ a polynomial in $(as)^n$. Each $b$ preserves integrality and replaces the torsion part by $bs$.

For $b=a$, the centralizers of $as$ and $(as)^n$ coincide. The support theorem `kpIntegralJordanSupport` applied to $ax$ and $(ax)^n$ then gives the same support, since taking the $n$-th power of any conjugate of $u$ preserves and reflects membership in $K$. The latter follows from coprimality and convergence of iterated residue-characteristic powers. Oddness gives the same split lift at $x$ and $ax$ because their powers agree. Conjugation equivariance of the star map gives the asserted value at $y$.

For $b\ne a$, a nonzero unit value implies $y=zk$ with $k\in K$ and $z$ centralizing $bs$. Consequently $z$ centralizes $(bs)^n=(as)^n$, hence $as$ and the block scalar $b/a$. Thus $z$ preserves the partition into blocks where $b/a$ is one and the remaining blocks. Both parts are nonempty by the normalization at $i$ and $b\ne a$. The two weight properties give $w(y)=w(z)=0$.
