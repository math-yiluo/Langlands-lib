# Lifting socle vectors with a unit in the top image

`Langlands.Algebra.exteriorCupFreeness` proves
[`ExteriorCupFreenessStatement`](ExteriorCupFreeness.md). Write $B_s$ for the
exterior basis monomial indexed by $s\subseteq I$. By the
[socle criterion](ExteriorSocleProof.md) `Langlands.Algebra.exteriorSocle`,
it suffices to lift each $x\in R$ killed by all nonempty monomials through
the operator $B_I$. We construct such a lift by right multiplication.

Call $z\in R$ invariant if $\alpha(z)=p(z)$. Every $x$ as above is
invariant. Indeed, the only term that can survive in the expansion of
$\alpha(x)$ is $c_\varnothing p(B_\varnothing\cdot x)=p(x)$, since both
$c_\varnothing$ and $B_\varnothing$ equal $1$.

For an invariant $z$ and arbitrary $w\in R$, multiplicativity gives
$$
\begin{aligned}
\sum_s c_s p(B_s\cdot(wz))
  &= \alpha(wz) = \alpha(w)p(z) \\
  &= \sum_s c_s p(B_s\cdot w)p(z)
   = \sum_s c_s p((B_s\cdot w)z).
\end{aligned}
$$
Injectivity of $f\mapsto\sum_s c_s p(f(s))$ therefore gives
$B_s\cdot(wz)=(B_s\cdot w)z$ for every $s$. Keeping $p(z)$ on the right
avoids any commutativity assumption on either ring.

Choose $y$ such that $u=B_I\cdot y$ is a unit. Each nonempty $s$
intersects $I$, so $B_s B_I=0$ by `ExteriorAlgebra.basis_mul_of_not_disjoint`.
Thus $u$ is invariant. The induced maps on units agree on $u$, hence on
$u^{-1}$. For $x$ in the socle, $z=u^{-1}x$ is now invariant by
multiplicativity. The desired lift is $yz$, since
$$
B_I\cdot(yz)=(B_I\cdot y)z=u(u^{-1}x)=x.
$$
The socle criterion applies to the given finite-dimensional $F$-algebra
with its compatible exterior action and yields freeness as a left module.

The motivation is the projective case in Ngô, *Le lemme fondamental pour
les algèbres de Lie*, Proposition 7.5.1, pp. 122–123. This algebraic
argument concerns the underlying module. A geometric application would
have to verify the expansion, its uniqueness and the unit hypothesis.
