# Power maps on Archimedean multiplicative Haar measures

`KPTraceArchPowerMeasureStatement` states that for a positive integer $d$ the map $x\mapsto x^d$ pushes any multiplicative Haar measure $\mu$ to $d^{-1}\mu$ on each of two groups. These are the units of the nonnegative reals and the multiplicative group of an infinite completion of a totally complex number field. Both use Borel measurable spaces. These identities supply the power factors for split and complex central measures.

## Proof

`kpTraceArchPowerMeasure` applies a common annulus argument. On a commutative locally compact second countable Hausdorff group, a continuous surjective power map with finite kernel is open and proper, hence pushes Haar measure to a scalar multiple of itself. Take a continuous nonnegative multiplicative radius $\rho$ assuming the value $2$ at $u$ and with compact inverse image of $[1,4]$. The set $U$ of radii in $[1,4)$ has finite positive measure. Induction partitions the set of radii in $[1,4^d)$ into $d$ translates of $U$ by powers of $u^2$. Its preimage by the power map is $U$. Comparing measures and cancelling the measure of $U$ determines the scalar.

For positive reals the radius is the underlying real value and powering is bijective. For a complex completion the radius is the complex norm after the field identification. The closed annulus is compact and avoids zero. Powering is surjective and its kernel lies in the finite group of roots of unity.
