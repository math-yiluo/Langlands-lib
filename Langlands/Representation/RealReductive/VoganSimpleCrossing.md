# Adjoint degrees at a simple reflection

`RealReductiveGroup.InCompactChamber` means that the imaginary part of every positive compact root is nonnegative on a real Cartan element $D$. In particular $D$ may lie on walls.

`crossingSum_simple` bounds the crossing sum from `VoganBottomCrossing` for a family of weights whose nonzero members are compact roots without repetitions. For a connected group, a compact Cartan, a positive system and a simple positive compact root $\alpha$, the sum for $D$ in the chamber and $s_\alpha D$ is at most $\operatorname{Im}\alpha(D)$.

The proof expands reflection on the Cartan and identifies evaluation there with reflection on weights. A compact root strictly positive on $D$ is positive in the system, since its negative cannot belong to the positive compact roots. The reflection permutes the other positive compact roots as in `CompactNumeratorDenominator`. Thus only $\alpha$ can cross from positive to negative, and by negation only $-\alpha$ can cross the other way. Each contributes at most once to the sum before division by two. This estimate is an internal consequence of the compact reflection formulas, used to control the cost of changing the grading direction.
