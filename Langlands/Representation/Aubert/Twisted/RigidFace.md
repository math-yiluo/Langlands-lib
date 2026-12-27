# Recovering the action on a face

`Langlands.Aubert.Twisted.FaceAction.ofTits` gives a criterion for applying the
component comparison associated with AGIKMS, Appendix B, Theorem B.2.3(5).
This is an internal argument. Let `E` be a comparison, `f` and `g` twists
of the inner and outer families, and assume Levi compatibility for the coarse
parabolic of `E`. Suppose that the ambient family consists of distinctly
indexed parabolics containing the base subgroup of a Tits system.

Write $F(s)$ for the embedded face, $n$ for the translating element and
$a=n^{-1}g.θ(n)$. The parabolic formula of `E` expresses membership after
translation by $n$ through a product of an inner parabolic with the coarse
radical. Applying the twists to these two factors, and using surjectivity for
the reverse implication, gives `conjugate_iff`. Consequently
$$
a^{-1} y a \in P_{g.a(F(s))} \quad\Longleftrightarrow\quad
y \in P_{F(f.a(s))}.
$$
By `Group.IsTitsSystem.eq_of_conjugate_of_le` the two parabolics coincide.
Injectivity identifies their indices and `mem_of_conjugate_le` puts $a$ in
the common subgroup. This proves `conjugate_face`.

The image of an embedded simple root belongs to the corresponding transformed
singleton face and lies outside the empty face. The difference consists of
one root, giving equivariance on roots. Surjectivity of the permutation on
finite subsets gives the translation condition for every index. Thus the
comparison only needs control of $a$ modulo the appropriate parabolics.
