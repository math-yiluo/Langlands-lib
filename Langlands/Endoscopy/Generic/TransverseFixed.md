# Twisted fixed subgroups and rational weight dilations

`turn` uses the automorphism $b=\alpha\circ\operatorname{Int}(s)$. Its
differential is intertwined with the twisted adjoint differential by the
differential of $\operatorname{Int}(s)$, so semisimplicity passes to it.
Equivariance of the differential gives `commutes` for conjugation by a fixed
rational point.

For `dilation`, represent the fixed subgroup of $b$ by the closed equalizer
and write $i$ for the inclusion. Testing fixedness on tangent vectors over
the dual numbers identifies the fixed tangent space with the range of the
differential of $i$. This differential is injective and respects brackets.
Transfer the triple through the inverse Lie equivalence and apply
`LieTrace.sl2Dilation` in the fixed subgroup. Its rational point maps to a
fixed rational point in the ambient group. Transport of the bracket gives
the weight equation in the subgroup, and equivariance of the differential
carries the required adjoint action back to the ambient space.
