# A common exponential chart for a finite geometric sum

`TraceFamilyStatement` formalizes the simultaneous scaling step in
Waldspurger (1995), V.3, pp. 63–64. Let \(G\) be connected reductive over a
nonarchimedean local field of characteristic zero. Fix a kernel \(P\) and
its normalization \(N\), with ambient and toral measure factors \(a\) and
\(b(x)\). There is an exponential chart such that the following holds.

Choose a finite family of regular points \(x_i\), a zero neighborhood in
each Lie centralizer, two Lie algebra tests \(f,g\), and any zero neighborhood
in the field. There is a nonzero \(s\) in the last neighborhood and a pair
of group tests obtained from \(f(s^{-1}X),g(s^{-1}X)\) by extension through
the chart. Whenever the first group test is nonzero at a conjugate of
a point of the torus of \(x_i\), that torus point has a logarithm in the
prescribed neighborhood.

Write \(c=a|s|^{\dim\mathfrak g}\), using the residue-normalized absolute
value. For any family of truncation sets indexed by an additive commutative
group, the group kernel integrated over these sets using quotient
representatives equals \(c\) times the truncated Lie kernel. Consequently,
if the group integrals have a `HasRayExpansion` with coefficients \(p_\xi\),
the Lie integrals have one with coefficients \(c^{-1}p_\xi\).

For quotient subgroups contained in the respective tori, choose quotient
measures, weights on the pairs of cosets, and complex coefficients \(a_i\).
Write \(H_i\) for `fixedTorusPair` with the absolute group discriminant and
\(J_i\) for `fixedCartanPair`. Integrability of \(J_i\) implies integrability
of \(H_i\) for the specified measures. The integral identity is
\[
 \sum_i a_i\int H_i(t)\,dt
   = c\sum_i a_i\frac{b(x_i)}a\int J_i(Z)\,dZ.
\]
The same tests work for all these choices, including weights depending on
the truncation parameter. The identities use the total integral convention
of Lean. Existence of a group expansion and integrability of the Lie terms
for particular weights require separate arguments.
