# Finite conjugacy in self-adjoint matrix groups

For the finite conjugacy support condition in Mœglin–Waldspurger,
vol. 1, I.5.2, p. 121, this module derives a matrix group lemma.
Let $F$ be an `RCLike` field, $H$ a polynomially defined subgroup of
$\mathrm{GL}_n(F)$ stable under conjugate transpose, and $s$ an
arbitrary invertible matrix. `LieProjection.finite_conjugacy` gives a
finite subset of $H$ whose $H$-conjugates cover the intersection of
$H$ with the ambient conjugacy class of $s$.

The construction uses the real bilinear form
$$
   B(X,Y)=\operatorname{Re}\operatorname{tr}(X^*Y).
$$
Taking adjoints shows symmetry, and the trace of $X^*X$ is real and
vanishes only at $X=0$. Consequently every real subspace is complementary
to its orthogonal subspace. Cyclicity of trace gives
$$
   B(X,aYa^{-1})=B(a^*X(a^*)^{-1},Y).
$$
For closed $H$, its real Lie algebra is stable under conjugation by
$a^*\in H$ for $a\in H$. Hence the orthogonal complement is stable
under conjugation by $a$. `LieProjection.orthogonal` projects onto
the Lie algebra along this complement.

Polynomial equations in the entries and inverse entries define a
closed subgroup in the topology on the units. The closed subgroup
theorem supplies `IsExpLieAlgebra`, so `LieProjection.local_conj`
applies. The result now follows from `PreconnectedCover.finite_conjugacy`
in `ArchOrbitEquations`.
