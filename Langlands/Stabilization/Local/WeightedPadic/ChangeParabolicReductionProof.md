# Transporting the twisted weighted trace across a wall

`changeParabolicReduction` proves `ChangeParabolicReductionStatement`.
It assumes `BlockRegularityStatement`, `CentralVanishingStatement` and
`AdjacentTransportStatement`. The third input supplies the operator identities
in [ParabolicTransport](ParabolicTransport.md). The argument below derives the
comparison of weights and traces from those identities. It uses the order of
factors and the half displacement of the inverse product in the chamber
formula of Waldspurger, *La formule des traces locale tordue*, arXiv:1205.1100v2,
§2.7, p. 39.

## The regular limit

Write $M_Q(\ell)$ and $M'_Q(\ell)$ for the chamber operators in the two
blocks. Let $v$ be the restricted root of $\alpha$, positive for the old base.
Put $t=\ell(v)$, $H=U(t/2)$ and $A_0=A(0)$. The wall equations at $\ell$
and $\ell/2$ imply

$$
 M'_Q(\ell) A(\ell) H = A_0 M_Q(\ell)
 \begin{cases}
 U(t) & \alpha\in Q,\\
 H^2 & \alpha\notin Q.
 \end{cases}
$$

Indeed, for a positive chamber the forward ratio inserts $U(t)$.
Move $H$ past this factor and the forward ratio, then use the positive
product equation at the half displacement to remove $H$. On the other
side the forward ratio inserts no factor and the product equation supplies
a second $H$. This is `transport_term`, evaluated on each vector.

Let $M^+_Q(\ell)$ equal $t M_Q(\ell)$ on the positive chambers and zero
elsewhere. `positive_germ` proves that this family retains smoothness and
agreement on walls. Across any wall where membership of $\alpha$ changes,
`IsAdjacentAlong` forces $v$ to be a multiple of the wall normal, so the
factor $t$ vanishes on that wall. For the weighted chamber sum $S$ with
the usual inverse theta denominators, `transport_sum` gives

$$
 S(M')(\ell) A(\ell) H x = A_0\bigl(S(M)(\ell) H^2 x +
 S(M^+)(\ell) E(t)x\bigr),\qquad
 E(t)=t^{-1}\bigl(U(t)-U(t/2)^2\bigr).
$$

At $t=0$ the formula still holds with $E(0)=0$ because $U(0)=1$.
The product rule gives derivative $U'(0)/2+U'(0)/2$ for the square.
Thus the numerator has zero derivative at zero, and `half_error` gives
$E(t)\to 0$. The Banach-space extension theorem `banachWeight` gives a
finite limit for $S(M^+)$ through the common regular domain. The error
term tends to zero. By `regularWeight` and the block regularity identities,
the other sums tend to the two prescribed weights. The regular domain is
dense, so uniqueness of the limit yields $W'A_0 x=A_0 W x$.

## A common level and the trace

Fix an inducing representation and a test function. In each compact picture,
`PolynomialIntegration.polynomial` expresses the integrated action as a
finite sum of phases times finite-rank endomorphisms. The sum of their
ranges is finite-dimensional. Pull a finite generating set back through
the identification at zero. Smoothness gives open stabilizers of those
vectors and `Induces` converts their fixed-vector equations into right
invariance of the original sections. Thus at every sufficiently small
level the integrated action factors through the block inclusion, uniformly
in the parameter. `factor_eventually` constructs the factor using a linear
left inverse of that inclusion.

Choose a level small enough for both pictures and contained in both
compact subgroups, using cofinality for the first system and block existence
for the second. If the integrated action is $iT$, the finite-rank trace
identity computes the weighted character as the trace of $W T i$ on the
block. On the dense set from adjacent transport, $A_0$ intertwines the
compressed actions $T i$ and also intertwines the weights by the limit
calculation. It is invertible there, so conjugation preserves the trace.
Continuity on the torus from `rationalWeightedCharacter_of_blockRegularity`
extends the equality to every parameter.

## All base chambers and the height identity

`newHeights` and `rebase` retain the indexed parabolics, height data and
realization while choosing any specified chamber as base. The common
embedding, origin map and compact subgroup transport the base-dependent
conditions. Equality of the Levi inclusions gives equality of the linear
height maps by restriction of characters. Evaluating the common origin map
at the identity gives the same translation term. This proves equality of
the affine heights, hence equivalence of `IsRationalPhi` for every map and
measure in the statement.

For admissible ambient character, choose the unique weighted family for
each rebasing. The predicate `IsWeightedFamily` depends only on the base,
indexed parabolics and realization, as `same_base` verifies by unpacking
the structures. At a fixed representation, parameter and test, regard the
values at the various bases as chamber functions constant in an auxiliary
dual variable. Adjacent equality gives a smooth family. Applying
`family_eq_of_protected_signs` at zero with no prescribed signs compares
any two chambers. Uniqueness identifies both endpoints with the original
families. Finally, under the unitary hypothesis, central vanishing either
lifts admissibility from the Levi or characterizes both weighted families
by equality to zero. This covers the excluded central case as well.
