# Rational origins in a real K-Levi space

In the construction of Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, I.3.5 (1), pp. 64–65, the twisted Levi spaces
are subspaces of the ambient components. A rational origin supplies
coordinates on each of them. `KLeviSpace.withOrigins` keeps the supported
indices and their parabolic pairs and uses a new family of such coordinates.

`Langlands.Endoscopy.MW.KLeviOriginsStatement` expresses independence of
this choice. There is exactly one equivalence of the two disjoint unions
of rational points that preserves the inclusions in the ambient K-space.
If the new origin on component $i$ has old coordinate $b_i$, then
the new coordinate $x$ has old coordinate $x b_i$, and the new twist
is $\operatorname{Int}(b_i)\theta_i$ for the old Levi twist $\theta_i$.
This follows from the two actions in a rational chart.

This identification preserves the semisimple and strongly regular loci,
geometric conjugacy and stable conjugacy in the sense of (st1). The
induced frames and covering groups may be chosen independently in the two
presentations. For this comparison one combines translation on each Levi
component with the inner change of the corrected maps in I.3.5. The
correction of the Galois differences is the one used for stable conjugacy
in I.4.7, pp. 85–86.
