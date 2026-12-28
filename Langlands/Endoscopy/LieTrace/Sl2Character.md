# Integral weight scaling by a character

Let \(B\) be a commutative bialgebra over a characteristic-zero field \(k\).
Use convolution on its linear dual and the commutator bracket on
derivations at the counit. Suppose \((h,z,f)\) is an \(\mathfrak{sl}_2\)
triple of such derivations.

`Sl2CharacterStatement` says that for each \(t\in k^\times\) there is a
single \(k\)-algebra homomorphism \(\chi:B\to k\) with
\[
  \chi * x = t^m (x * \chi)
  \qquad\text{whenever } [h,x]=m x,\quad m\in\mathbb Z.
\]
Here \(x\) is a derivation at the counit. The convolution factors in this
formula are linear maps.

This is an algebraic step toward the adjoint dilation used for descent of
orbital integrals. It combines integral weights on finite-dimensional
representations (`IntegralSl2Weights`) with the extension of a derivation
at the counit to a left-invariant derivation
(`GroupScheme.Lie.LeftInvariantDerivations`). For a coordinate Hopf algebra,
the character describes a rational point. The statement only asks for a
character at each parameter and makes no assumption of finite generation,
cocommutativity or an antipode.
