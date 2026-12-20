# Dilation and regular cameral evaluation

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §2.2.3 (p. 31),
describes the action of the multiplicative group on the regular
centralizer over the dilation action on the base. The cameral description
in §2.4 (pp. 33–36) identifies the centralizer over the regular semisimple
locus with a torus split by a choice of outer frame and toral lift.
`Langlands.Ngo.CameralDilationStatement` formulates the compatibility
needed to use these descriptions together when twisting by a line bundle.
It is a derived statement. This module defines the proposition.

Let $A$ be an outer twist of the toral cover over an arbitrary base
scheme over a field. Suppose a group scheme $J$ over its quotient has a
cameral evaluation $u$ satisfying `Cameral.Evaluation.Regular`. Let $E$
be a dilation of the twisted cover and let $\sigma$ be a dilation of the
total space of $J$ over the induced dilation of the quotient, acting by
group homomorphisms between fibres as in `Hitchin.GroupDilation`.

On a test scheme $T$, fix a parameter $c$ landing in the regular open, a
frame $p$ consisting of an outer label and a toral lift, and a point $y$
of $J$ above $c$. For a unit $r$ on $T$, take a frame $p'$ over $r c$
with the same outer label and the dilated lift, and a point $y'$ over
$r c$ whose underlying map is $\sigma(r,y)$. The asserted equality is

$$
 u_{p'}(y') = u_p(y) \quad\text{in}\quad
 \operatorname{Hom}(X,\Gamma(T,\mathcal O_T)^\times).
$$

The formulation allows any evaluation with these regular charts. Indeed,
using the original chart to identify the source fibre with the split
torus gives a family of homomorphisms between split tori parametrized
by $\mathbb G_{m,T}$. Relative rigidity over its connected fibres
explains why the value at the unit should determine the whole family.
This argument motivates the generality of the statement even over
nonreduced test schemes.
