# Opposite comparison for a specified extension on the Levi

This module combines the full comparison of `RationalAssembledMate`
with the character calculation of `InductionCharacter`. It gives the
input of `RationalAssembledImages` for the full groups in the index-two
setting of AGIKMS Appendix B, §§B.2–B.5.

For the standard and opposite parabolics in a common rational chart,
`standardFinite` and `oppositeFinite` deduce finite length of the
restriction of the full induction from finite length of the coefficient.
The connected normalized induction functors preserve finite length,
so `Parabolic.preservesFiniteLength` applies, followed by restriction to
the normal subgroup of finite index.

Assume the chart and face compatibility data of `assembledMate` and a
finite-length full Levi coefficient $A$. Suppose the assembled Levi
dual of $A$ is identified with $\delta\otimes Y$, where $Y$ is the
chosen full Levi representation and $\delta$ is trivial on the connected
Levi. `assignedAssembledMate` gives `AssembledComparison` from $i_Q A$
to $i_R Y$, with character

$$
 \chi_z\,\widetilde\delta, \qquad
 z=\texttt{rationalExteriorSign}.
$$

It evaluates `assembledMate` at $A$ and composes with `indAssignedIso`.
The latter uses the specified equivalence on the inducing values and
the lift of $\delta$ through the common component representative.
The resulting character is trivial on the connected group and has
open kernel. Hence `AssembledComparison.restrict_transport` and
`AssembledComparison.fullEndomorphisms` apply to this very comparison.
`AssembledComparison.images` also requires the label and assignment
data for the same product character on the summands.
