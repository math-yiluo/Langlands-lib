# Split comparison in inversion coordinates

This module derives a coordinate criterion for the archimedean split case of AGIKMS v3, Theorem 1.8.1, with the ground-field multiplier of §1.7. The inputs include a split presentation, the real trace description on the crossings, cuspidal Jacquet existence, inducing data, Levi symmetry and entire Jacquet families.

For the target label $j$, let $A$ be any real basis of the reverse inversion space. Use measure `coordinateQuotient A r`, obtained by pushing forward ordinary real coordinate volume scaled by $r$ in each coordinate. Write $M$ for the matrix of the transported inversion basis of $B$ in $A$, after matching the indices. `RootBases.splitCoordinateScale` has real value

$$
  Q = \left(\prod_{\alpha\text{ crossed from the base to }j}q_\alpha\right)
  |\det M|^{-1}.
$$

Here the $q_\alpha$ compare the individual split measures with the wall measures of $B$ at scale $r$. `labelMeasure_eq_rootVolume` transports the root volume along the equality of the ratio from the base with the original lift. Applying `SplitWalls.splitMeasure_eq` and `rootVolume_eq_smul_coordinateQuotient` gives `splitMeasure_coordinates`. The split measure is $Q$ times the chosen coordinate quotient. Nonvanishing of the split measure gives $Q>0$.

Suppose the normalized family is regular at imaginary parameters and given by the coordinate integral with multiplier $k$ times the ground product for a complex unit $k$. `whittaker_iff_coordinateScale` applies `IntegralComparison.rescale` to the comparison for unit bases. The residual constant is $k^{-1}Q$, so nonvanishing of the source Jacquet functional detects exactly $Q=k$. `exceptional_iff_coordinateScale` pulls the source family back along the additional carrying lift using the equal-chamber translation. The same test applies. In particular, for the unchanged ground product the criterion is $Q=1$. These identities compute the required compensation and leave the input split charts and their wall scales to the particular model.
