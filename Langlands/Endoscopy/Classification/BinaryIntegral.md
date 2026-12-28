# The ordinary integral comparison and its application to the twisted ray

These two internal propositions separate the local calculation in `BinaryRealizationStatement` from transport to a packet table. They use the coordinates, compatible measures and root factor specified in `BinaryRealization`.

`BinaryIntegralStatement` concerns an arbitrary admissible normalized upper Borel induction of $(\chi,\chi^{-1})$ and an arbitrary split binary chart. For each open subgroup $J$ it asks for a compact open subgroup $K$ of the connected torus contained in $J$. For every sufficiently small nonzero field element $t$, there must be a Schwartz–Bruhat function on $\mathrm{GL}_2(F)$ whose regular twisted orbital integrals satisfy `BinaryGL.Regular` for the average of the two normalized translates at $t,t^{-1}$ and whose ordinary distribution character satisfies

$$2\,\Theta(f)=\chi(t)+\chi(t)^{-1}.$$

Here smallness is measured in the field topology at zero, via the filter pulled back along $F^\times\to F$. Thus the level is fixed before the coordinate varies. The distribution and the orbital measures use the same Haar measure. This formulation comes from the two weights of `BinaryParameterStatement` and the coefficient of the even orthogonal row of `LocalSystem.BinaryRay`. It uses no character relation on a packet.

`BinaryReductionStatement` says that this integral comparison implies `BinaryRealizationStatement`. The intuition is that the pinned twist in degree two divides by the determinant, a central correction invisible on this induction. The Whittaker normalization should then identify the extended trace with the ordinary one. A lift by reciprocity of a nonzero topologically nilpotent element gives a direction whose powers, even after multiplication by any fixed element, eventually enter every required neighborhood. The file states these propositions without proving them.
