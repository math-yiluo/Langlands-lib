# The compact finite model of theta-stable parabolic coinduction

Let $Q$ be a theta-stable parabolic with complex Lie algebra $\mathfrak q$
and compact Levi subgroup $B$. For a $(\mathfrak q,B)$-module $W$,
`Coinduced.moduleRep` is the following $(\mathfrak g,B)$-module. Take the
$B$-finite part of $\operatorname{Hom}_{U(\mathfrak q)}(U(\mathfrak g),W)$
with actions
\[
  (k f)(a)=k\, f(\operatorname{Ad}(k^{-1})a),\qquad
  (X f)(a)=f(a X).
\]
`Coinduced.counit` evaluates at $1$. These definitions are the algebraic
coinduction construction for the inclusion `Q.coinductionMap`.

The proof of `intermediateTangent_mem_lie` first differentiates the adjoint
action on the negative of the grading element. Linear functionals annihilating
$\mathfrak q$ show that the bracket with a tangent vector belongs to
$\mathfrak q$. The opposite nilradical component of that vector therefore
commutes with the grading element by directness of the sum. This component
vanishes since it lies in the strictly negative part.

Checking left covariance on Lie generators suffices by `envInduction`.
This criterion shows that the group preserves the covariant maps. Right
translation preserves them by associativity, and preserves finite vectors by
`isFiniteVector_bilinear_of_covariance` applied to the finite-dimensional
family of Lie operators. The representation laws follow from the bracket in
the enveloping algebra and covariance of adjoint action on its generators.

For `Coinduced.isGKModule`, the adjoint action on the enveloping algebra
has continuous finite orbits by `adjointOrbitProperties` from
`CompactEnvelopingInductionCompatibleProof`, restricted to $B$. Extend linear
functionals from the subspace and apply `continuous_linHom` and
`hasDerivAt_linHom`. Along a curve tangent to $X$, inversion gives the
source derivative $a\mapsto -Xa+aX$. The coefficient term $Xf(a)$ cancels
$f(-Xa)$ by left covariance since $X\in\mathfrak q$. This leaves the stated
right translation.
