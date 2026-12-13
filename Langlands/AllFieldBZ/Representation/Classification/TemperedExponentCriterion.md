# The weak Jacquet criterion for the general linear group

`Langlands.AllFieldBZ.Classification.GLTemperedExponentCriterionStatement`
states the following equivalence. Let $F$ be a nonarchimedean local field
with topological data $T$, and let $G=\mathrm{GL}_n(F)$ with $n>0$.
Take an admissible complex representation $\rho$ on $V$ and a character
$\omega:F^\times\to\mathbb C^\times$ of absolute value one such that
$\rho(aI)v=\omega(a)v$. The field and vector space lie in universe zero.

* For every Haar measure on the Borel space $G/Z(G)$, $\rho$ satisfies
  `IsTemperedModCenter`. This requires admissibility and a unitary central
  character for which the absolute values of all matrix coefficients
  formed from smooth dual vectors and vectors in $V$ belong to
  $L^{2+\varepsilon}$ for every real $\varepsilon>0$.
* `WeakJacquetBounds T ρ` holds. For every standard upper parabolic of
  block shape $B$, restrict the normalized Jacquet representation to the
  block scalars $(F^\times)^{\ell(B)}$. For each generalized eigencharacter
  $\chi$ of this restriction with open kernel one has $|\chi(a)|\leq 1$
  whenever the normalized absolute values $|a_i|_F$ are nondecreasing
  in the block index. Equality of successive absolute values is allowed.

This formulation adapts `Langlands.GLTemperedExponentCriterionStatement`
in `Langlands.Representation.Classification.TemperedExponentStatement`
to `LocalFieldPackage`, allowing positive characteristic, and assumes
unitarity of the given scalar character. It spells out the analytic condition
and the generalized exponents using the field-independent definitions and
$T$'s normalized Jacquet functor. The forward direction supplies bounds for
individual inducing factors. The converse allows bounds for the induced
representation to imply the analytic condition without assuming its
irreducibility. This file states the criterion without proving it.
