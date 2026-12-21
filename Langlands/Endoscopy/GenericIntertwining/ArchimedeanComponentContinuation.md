# Continuing the reflection equation of a smooth intertwiner

In the stable case of AGIKMS (arXiv:2410.13504v3, §§1.2–1.3 and §1.7),
the image of restriction is the graph of a reflection on the subgroup
sections. This module continues its defining relation using only the
connected operator family. For the source use
$R_A f(h)=A f(\tau h)$ and for the target use $R_B$.
`compatible_iff_twist` proves that simultaneous application of $T$ in both
charts preserves the image precisely when $TR_A=R_BT$. Necessity follows
by extending an arbitrary subgroup section. For sufficiency the equation
applies to either chart of each full section.

Fix the two compact pictures and suppose all the connected Hilbert tests
of `ArchimedeanTests` are meromorphic with common regular domain $U$.
When the target inducing representation is admissible, the finite expansion
in `ArchimedeanPicture` on a fixed compact-finite input shows that any
fixed algebraic linear form gives another meromorphic scalar test. In
particular it can include the target reflection. The source reflection
preserves compact finiteness by `kFinite_pull`. If the equation holds
on the intersection of $U$ with a nonempty open set, the scalar identity
theorem continues it through $U$ on compact-finite inputs. Hilbert dual
separation and injectivity of the smooth embedding give equality of
smooth sections.

`continue_compatible` transports the initial relation to the fixed
pictures, applies this argument, then extends by compact-finite density.
It assumes continuity of the two reflections and of the connected map
at the parameter being evaluated, in the chosen subgroup section
topologies with Hausdorff target. Finally it transports the identity
back to the actual parameter. This proves the image condition throughout
$U$ without a full-group continuation hypothesis. The argument applies
also to a normalized family with its own regular domain and initial
equation. No value at a pole outside the regular domain is asserted.
