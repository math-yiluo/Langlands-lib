# Evaluation and the universal property of compact finite coinduction

`Coinduced.isRightAdjointValue` identifies the module from `VoganCoinduced`
with a right adjoint value for the inclusion of the parabolic pair into the
intermediate pair. The coefficient space has universe `max u w`, large
enough to include the maps from the ambient enveloping algebra.

For an intermediate module $T$ and a map $f:T\to W$ intertwining the compact
Levi and the parabolic Lie algebra, `transpose` sends $x$ to
\[
  a\longmapsto f(a\cdot x).
\]
The Lie intertwining condition gives left covariance on generators. Induction
on enveloping expressions extends adjoint covariance of the action on $T$.
Thus the displayed map intertwines the compact Levi actions and its values
are finite vectors. It intertwines the ambient Lie actions by associativity,
and evaluating at the unit gives $f$.

Conversely, for any intermediate intertwiner $g$ into the coinduced module,
`intertwiner_apply` proves $g(x)(a) = g(a\cdot x)(1)$ by induction on $a$,
allowing an arbitrary argument in place of the unit during induction. This
gives uniqueness. Evaluation itself intertwines the compact Levi because
adjoint action fixes the unit, and the parabolic Lie algebra by left
covariance. This proves the mapping property in `ModuleRep.IsRightAdjointValue`
directly from the two actions.
