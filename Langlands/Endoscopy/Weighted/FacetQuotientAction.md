# Residual actions on Lie quotients and invariant tests

This is a consequence of the reduction and equivariance data in
`FacetCompact`. It transfers the finite action used for facet tests in
Waldspurger, *Endoscopie et changement de caractéristique* §§2.2–2.3
and *Changement de caractéristique et intégrales orbitales pondérées* §3.3,
to the additive quotients in `FacetQuotients`.

Fix a `Compact f M` at a position $v$. For each rational depth $d$,
let $q_d$ be the equivalence from the rational Lie lattice modulo its
strict lattice to the common grade, given by `Chart.Coordinates.quotient`.
`Compact.actQuotient` sends a class $x$ to
$q_d^{-1}(m\cdot q_d(x))$ for $m$ in the finite group `M.H`.
`quotient_act` proves the intertwining identity by cancellation.
Applying the injective $q_d$ proves the group laws for `quotientAction`,
and the additive equivalence gives the distributive laws. This action
is defined for a specified compact reduction. For an element of the compact
subgroup, `actQuotient_red_mk` identifies the action of its reduction on a
class with the class of the adjoint translate of any representative.
This follows from `Compact.equivariant`.

For two realizations of the same transport at a fixed position, given a
`CommonModel`, `CommonModel.compare_actQuotient` identifies the two actions
under `Chart.Realizes.compare`. Applying the second grade equivalence
reduces the identity to `quotient_act` on the first side.
`compare_orbit_iff` compares two families of classes indexed by all rational
depths. If a single compact element carries one family to the other, lift its
reduction through the surjective map on the opposite side. Equivariance at
each depth shows that this one lift works throughout. The converse uses
surjectivity in the other direction and injectivity of the comparison.

`Compact.inflate_smul` pulls an inflated test back by a compact element.
On the lattice use equivariance. Outside it both values vanish, since the
inverse element also preserves the lattice. In `inflate_invariant_iff`,
surjectivity of both group and Lie reduction then recovers invariance of
the finite test from invariance of the inflation. The reverse implication
uses the same pullback formula. `CommonModel.invariant_iff` applies this
criterion on both sides, with exactly the same test on the common grade.
The comparison assumes the indicated reductions and does not require
faithfulness or any orbital integral formula.
