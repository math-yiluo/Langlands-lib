# Cubic shift sign

`KPCubicShiftSign` gives the cubic case of the sign calculation arising from the formula in Kazhdan–Patterson, *Towards a generalized Shimura correspondence*, Theorem 2.1(v). Suppose $F$ is a characteristic-zero nonarchimedean local field of odd residue characteristic and $g$ an integral unit of rank three with irreducible reduction and regular semisimple $n$-th power. Then `kpStarSign g` is one.

The proof `kpCubicShiftSign` uses the identity
\[
 R(g)=\det(\operatorname{tr}(g)I-g).
\]
To prove this identity, `kpRootSumDiscriminant_fin_three` indexes the skew derivation by the three increasing pairs and expands both determinants. The right-hand side reduces to the characteristic polynomial of the reduction evaluated at the residue of the trace. An irreducible cubic has no root in the residue field, so the determinant is a unit. The conclusion follows from `kpStarSign_eq_one_of_unit_rootSum`.

In `kpSmallPrimeShiftSign_three` the expected multiplier is $(-1)^{2a}=1$, giving `KPSmallPrimeShiftSign` for $d=3$ under the same residue characteristic condition.
