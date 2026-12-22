# Translated evaluations in a family of smooth inductions

Let \(I(p(z))\) be smooth normalized induction of a unitary representation
with exponent \(p(z)\), and let \(V\) be a complex normed space.
`RegularEvaluation` asks that each linear map \(L_z:I(p(z))\to V\) be
continuous for the smooth topology. For every flat section \(F_z\), it also
requires weak complex differentiability on \(U\) of
\[
   L_z\bigl(I(p(z))(g^{-1})F_z\bigr)
\]
at each fixed group element \(g\), and of the restriction of this orbit
to the maximal compact \(K\) with values in \(C(K,V)\). The first condition
on the orbit allows testing transformation laws at all group elements.
The compact restriction allows applying functionals that depend on the
whole compact picture.

Both tests extend by linearity to finite combinations of flat sections
with entire coefficients. The lemma `RegularEvaluation.precomp` uses this
to change the input. After transport by a fixed group element the new
input must have such a finite expansion. On \(K\) a single finite expansion
with extra continuous scalar coefficients in \(k\) suffices. Multiplication
by each of those coefficients is bounded in the supremum norm, so it may
be incorporated into the test.

In particular, when \(p\) is entire one can precompose with any fixed
Lie derivative. Moving the derivative past translation replaces its
direction \(X\) by \(\operatorname{Ad}(g)X\). Expansion in a real Lie
algebra basis gives continuous coefficients on \(K\). These formulas follow
by the identification with smooth Hilbert vectors in
`SmoothInductionHilbertEquiv` and the action formulas in `HilbertSmoothAction`.
The derivatives preserve the class of inputs by `FlatCombination.derivative`.

For two sets \(U_0,U\), `extendibleEvaluations` consists of families that
agree on \(U_0\) with a regular evaluation on \(U\). This is a subspace
stable under multiplication by entire functions, so `entireSaturation`
applies. When \(p\) is entire, this subspace is also stable under
precomposition with the Lie derivatives just described.
