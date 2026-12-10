# Counting covolume with a compact factor

Let \(R\) be a compact group and \(F\) a locally compact group, both
Hausdorff and second countable with their Borel measurable structures.
Suppose the second projection is injective on a discrete subgroup
\(\Lambda\) of \(R\times F\), and write \(\Delta\) for its image in \(F\).
The proposition `CompactFactorCountCovolumeStatement` asserts that for
counting-normalized compatible quotients,
\[
  \operatorname{vol}\bigl(\Lambda\backslash(R\times F)\bigr)
  =\mu_R(R)\operatorname{vol}(\Delta\backslash F).
\]
Both left quotients carry their Borel measurable structures. The
ambient measures are \(\mu_R\times\mu_F\) and \(\mu_F\), respectively,
with each factor measure finite on compact sets.

The proof `compactFactorCountCovolume` uses compactness of \(R\) to make
the second projection closed. Its restriction to the closed discrete
subgroup is injective, so \(\Delta\) is closed and discrete. A normalizing
function on \(F\) for counting measure on \(\Delta\) pulls back to one on
\(R\times F\). The two sums in the normalization are equal by the
bijection \(\Lambda\to\Delta\). The identity
`IsCompatible.eq_map_withDensity` expresses both quotient masses as the
ambient integrals of these functions. Tonelli's theorem gives the factor
\(\mu_R(R)\).
