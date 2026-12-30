# Compact families of eigenvalues over an algebraic closure

`CompactSpectrum.Family` packages monic polynomials of one fixed degree
with continuous coefficient functions. Over an algebraically closed normed
field, `Family.compact` proves that the union of their root sets over any
compact parameter set is compact. This works over the algebraic closure of
a nonarchimedean local field with its extended norm. The proof requires
neither local compactness nor completeness of the algebraic closure.

The purpose is to control torus parameters in the geometric correspondence
underlying Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, I.2.4, pp. 34–35 and I.4.11(i), pp. 95–96. The compactness lemmas
are derived auxiliary results. They make no assumption on transfer factors
and do not themselves establish a bound for the norm correspondence.

## Proof

Given an open set containing the roots at one parameter, each root $b$
admits a positive tolerance such that
$\lVert a-b\rVert < r\max(\lVert a\rVert,1)$ puts $a$ in that open set
for all sufficiently small $r$. Indeed, for $r<1/2$ the same inequality
bounds $\max(\lVert a\rVert,1)$ by $2(\lVert b\rVert+1)$. Take a common
tolerance for the finitely many roots. By coefficient continuity and
Mathlib's `Polynomial.exists_roots_norm_sub_lt_of_norm_coeff_sub_lt`,
every root at a nearby parameter meets the bound for some such $b$.
Degree zero is immediate. Thus a finite subcover of one root set also
covers all nearby root sets. A second finite subcover on the parameter
set proves compactness of their union.

Applying this first to characteristic polynomials and then to $X^m-y$
for $m>0$ proves `diagonal_power`. If $g^{-1}A^m g$ lies in a given compact
subset of the general linear group and $A$ is diagonal, each diagonal
entry of $A$ belongs to the compact set of $m$th roots of the eigenvalues
in that family. The proof uses continuity of the characteristic polynomial
coefficients from `BaseChange.SigmaLiftCharacterIdentity.Parameters`.
A finite product controls the matrix. Applying the same argument to the
inverse, also assumed diagonal, and using the closed embedding of units
as matrix and inverse yields a compact subset of the general linear group
containing all the original matrices $A$.
