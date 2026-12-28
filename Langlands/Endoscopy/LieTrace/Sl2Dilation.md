# Rational adjoint dilation

Let \(G\) be an affine group scheme over a characteristic-zero field \(F\),
and let \((h,z,f)\) be an \(\mathfrak{sl}_2\) triple in its rational
Lie algebra. `Sl2DilationStatement` asserts that for each \(t\in F^\times\)
there exists \(g\in G(F)\) such that
\[
  \operatorname{Ad}(g)x=t^m x
  \qquad ([h,x]=m x,\ m\in\mathbb Z).
\]
The point \(g\) works for all such \(x\) and \(m\) simultaneously.
In particular it sends \(z\) to \(t^2z\), and its inverse acts by
nonnegative powers of \(t\) on the nonpositive weight vectors.

This is the rational conjugation needed for the transverse slice in
orbital descent. It is the group version of `Sl2CharacterStatement` via
the coordinate Hopf algebra and the description of the Lie algebra as the
kernel of reduction from dual numbers. It does not assert that the choices
of \(g\) vary algebraically or multiplicatively with \(t\).
