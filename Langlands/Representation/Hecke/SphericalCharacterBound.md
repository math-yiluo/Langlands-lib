# Finite generation and character bounds in local Hecke algebras

These are internal local statements motivated by the question of atoms in
a spectral measure for the identity trace. Both use the rational points of
a connected reductive group over a nonarchimedean local field, with the
rational point topology and its Borel measurable space. This module states
both assertions and gives no proof of either.

`ReductiveCornerFiniteTypeStatement` asks for finite generation of the
complex convolution algebra of compactly supported, locally constant,
bi-\(K\)-invariant functions, for every compact open subgroup \(K\) and every
Haar measure. The algebra can be noncommutative. This is the algebra
finiteness property suggested by [finite generation as a module over the
Bernstein centre](../CuspidalSupport/HeckeAlgebraCenterFiniteStatement.md)
when the image of the centre is itself of finite type. In a commutative
corner, a finite set of algebra generators distinguishes all the complex
algebra characters.

`SplitSphericalCharacterUnboundedStatement` specializes to a simply
connected semisimple group with a split maximal torus and nontrivial
points on some test scheme. As in
[the hyperspecial commutativity statement](HyperspecialCornerCommutativityStatement.md),
\(K\) is the image of the integral points of a model with connected reductive
special fibre. The Haar measure gives \(K\) mass one. For each complex
algebra character \(\chi\) and each real \(C\) there must be an \(f\) in this
corner for which
\[
  |\chi(f)|^2>C\,\Re((f^*\ast f)(1)).
\]
Here \(f^*(x)=\overline{f(x^{-1})}\). The expression multiplying \(C\) is
the integral of \(|f(x^{-1})|^2\), hence the squared \(L^2\) norm for
unimodular Haar measure. No continuity assumption is imposed on \(\chi\).

The second question comes from the following elementary test for a
spherical discrete summand. If the identity trace integrates star characters
against a probability measure and the character \(\chi\) has mass \(a>0\),
then \(a|\chi(f)|^2\leq\Re((f^*\ast f)(1))\) for every \(f\). Taking \(C=1/a\)
in the assertion excludes this. Finite generation would also allow one
to use a generic linear combination of finitely many observables in this
spectral problem. This is the connection to the local moment condition in
[the simple trace comparison](../../Stabilization/TwistedElliptic/TamagawaSphericalComparison.md).
