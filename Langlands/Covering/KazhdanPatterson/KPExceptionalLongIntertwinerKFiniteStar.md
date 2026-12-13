# Continuing an averaged normalized value

`LongKFinite.strip` is the region where $n((l_j+\Re\nu_j)-(l_i+\Re\nu_i))<1$ for every $i<j$. The chamber $\Omega$ where $l+\Re\nu$ is strictly decreasing lies in this strip by `LongKFinite.chamber_subset`. When $l$ is strictly decreasing, $0\in\Omega$.

`LongKFinite.ne_zero_of_average` uses a target star average $A$ for the character conjugate by reversal, evaluated at a fixed group element. With $M_f,T_f,P_a$ as in `KPExceptionalLongIntertwinerKFiniteScalar`, suppose $F$ is holomorphic on $\Omega$, $F(0)\ne0$, and on a sufficiently far right comparison set

$$P_0\ne0,\qquad P_1 A(M_f)=P_0 F.$$

Then the holomorphic normalized operator on the flat family through $f$ is nonzero at zero.

The proof first obtains ordered normalization data from the root characters and the commutator law. They ensure that $T_f$ lies in the target section space throughout the strip. To see that $A(T_f)$ is holomorphic, the proof follows the parametric integration argument of `KPNormalizedFlatStarAverage`. On compact parameter sets, continuity of the enveloping derivative for the unit element gives joint continuity on each compact set of group elements. Local compactness extends this to all group elements. The star factor is continuous, and the integrand descends continuously to the star quotient by the section law. Compactness of that quotient gives a uniform bound over each compact parameter set. Pointwise holomorphy follows from the normalized family and the target height. The bounded integral theorem now applies.

On an open part of the comparison set, `LongKFinite.comparison` gives $P_1 M_f=P_0 q T_f$. Moving scalars through the integral and cancelling $P_0$ gives $F=q A(T_f)$. The identity theorem extends the equality over the convex open chamber $\Omega$. If the normalized value vanished at zero, so would its average and hence $F(0)$.
