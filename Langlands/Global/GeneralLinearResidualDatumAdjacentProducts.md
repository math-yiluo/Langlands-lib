# Adjacent steps and inversion products

Fix a family of parameters \(s:X\to\mathbf C^b\), a set of evaluation
points \(Y\) and source labels \(L\). Write \(w\) for the permutation
sending each source block to its target position. When target positions
\(i,j=i+1\) contain blocks \(a=w^{-1}i\) and \(k=w^{-1}j\) with \(a<k\),
interchanging them adds the single inversion \((a,k)\).
`inversions_swap_mul` proves this using
`permutationInversionCount_mul_simpleReflection` on the inverse of the new
permutation, then `permutationInversions_mul_of_length_additive`.

`inversionProductSpan_mul_pair` shows that multiplying a previous expansion
by a function of \(s_a-s_k\) with `HasPairClearing` for \(L_a=L_k\) gives
an expansion for the new permutation. On a generator we update just the
factor of the new pair. Span induction handles linear combinations.
`gapProductSpan.mul_pair` pulls this argument back to \(X\) and preserves
agreement at large ordered gaps.

For a previous family \(f:Y\to X\to\mathbf C\), `IsAdjacentProductStep`
requires that the new value satisfy
\[
 g(x)=\sum_t f(p_t,x)\,r_t(s_a(x)-s_k(x))
\]
for sufficiently large ordered gaps, with finitely many fixed points
\(p_t\) and each \(r_t\) satisfying the pair clearing condition.
The adjacency and order assumptions enter `IsAdjacentProductStep.mem`,
which applies the multiplication rule to each summand.

`mem_gapProductSpan_of_adjacent` applies to a family indexed by all
permutations. It assumes eventually constant values at the identity and
the displayed relation for each length-increasing adjacent interchange
and each output point. For any nonidentity permutation,
`PositiveSpherical.exists_adjacent_descent` gives a descent of its inverse.
Removing that interchange decreases the inversion count by one, so
induction proves membership in `gapProductSpan` at every point. This is
an algebraic criterion. It assumes the adjacent identities and the
one-variable analytic estimates they contain.
