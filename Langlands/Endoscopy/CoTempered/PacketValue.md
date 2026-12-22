# Recovering the maximal packet value from the normalized integral

The maximal operator in Step 4 of AGIKMS Theorem 6.5.1 is taken at zero by meromorphic continuation. The packet data give an operator on the induction from a product Levi, whereas the analytic family acts on inductions from the corresponding subgroup. `PacketSeries.maximalValue` proves the compact equality needed in `PacketCompact.value` from the packet's scalar integral normalization and the analytic family's normalization and regularity. The argument comparing the coordinates is internal.

## Scalar normalization on the product Levi

Write a point as $x=pk$ by Iwasawa decomposition. `flatValue` multiplies $f(x)$ by the unramified character at the projection of $p$. The hypothesis `PacketNormalization` concerns the original packet operator $B$. For every packet section $f$ and smooth dual test $\ell$, it asks for a meromorphic scalar function on the whole complex line agreeing on the convergence region with

$$
m(s)\int_{(wNw^{-1}\cap N)\backslash N}
 \ell\big(f_s(w^{-1}n)\big)\,d\mu(n).
$$

Here $m$ is the multiplier, $f_s$ is `flatValue`, and the quotient uses the specified representative and measure. At zero the function must be in meromorphic normal form with value $\ell((B_{\rm norm} f)(1))$. This condition uses only scalar integrals at the identity. It is an explicit input about the packet normalization, which the type `ParabolicModel.Operator` alone does not specify.

## Comparison with the compact series

`chart_flatValue` uses the projection formula for the embedded Levi, the character at zero and covariance to identify the twisted values with the flat chart. `rawCoefficient_eq` pulls a smooth functional back along the Levi equivalence and twists it by the unramified character with open kernel. The resulting functional is unchanged on vectors. The weak integral in `Lift.Realizes` therefore gives the scalar integral above before multiplication by $m(s)$. Descent in `Realizes` allows the chosen quotient representatives.

The analytic family is assumed normalized on the same region with normalizing factor $m(s)^{-1}$ and holomorphic in compact charts at zero. On the nonempty open region its coefficient agrees with the packet's scalar continuation. The meromorphic order of the difference is infinite there and hence at zero, giving agreement on a punctured neighborhood. The compact coefficient is analytic at zero, so uniqueness of meromorphic normal form gives equality at zero too.

The continuous section and projection of the packet parabolic transfer a supply of small open subgroups to the product Levi. Local compactness then gives cofinal compact open subgroups, so the smooth dual separates vectors. Applying the identity test to right translates of the section gives equality at every group argument in `packetValue`. Restriction to the compact subgroup in the maximal packet model gives `maximalValue`, before composing with the paired Levi extension.
