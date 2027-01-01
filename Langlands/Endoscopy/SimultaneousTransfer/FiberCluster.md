# Testing Levi restriction by cluster values

Fix an ambient matching problem `A`, a Levi problem `D`, and source and
auxiliary Levi inclusions `L` and `W`. Write $c_L$ for the normalized
source constant term. For a lower row $d$ and a source test $f$,
`lowerValue` is the linear functional
\[
  B_d(f)=D_d(c_L([f])),
\]
where $D_d$ denotes the lower matching sum on orbital classes. `Clusters`
asks that for every $\epsilon>0$ and every neighborhood of $d$ in the
lower row space, there be a common row $b$ in the neighborhood with
$|B_b(f)-B_d(f)|<\epsilon$. Both the test and the tolerance may affect
which row is used.

`FiberCluster` asks this only at rows whose projection is outside the
ambient strong locus. For each point of the corresponding closed singular
fiber, every sufficiently small compact clopen neighborhood of that point
must have its indicator on the fiber represented by an ambient test with
the cluster property. The condition involves no choice of stable transfer.
`fiberCluster_of_variation` proves it from lower slice variation. Indeed,
the lower sums are then locally constant for the constant term of each
indicator test, and common rows are dense.

Assume `RowLaws` and `LeviMatching.Compatible`. If $y$ solves the ambient
equations for $[f]$, its stable restriction is locally constant on the
regular auxiliary set. On common rows its value equals $B_b(f)$ by
`restrict_at_strong`. Hence on all sufficiently close common rows the
lower sum is the single value of the restriction at $d$.
`clusters_iff_eval` identifies the cluster condition with the equation at
$d$ by taking the distance between the two values as the tolerance if they
differ. The converse uses density.

Given ambient existence, `solves_iff_fiberCluster` proves equivalence
between `FiberCluster` and the restriction equations on **all** source
classes. At each exceptional row the kernel of the difference of the two
functionals contains every test vanishing on its singular fiber by
`restrict_off_boundary`. It contains representatives of small indicators
by the cluster condition. `LocalIndicators.all` therefore puts every test
in the kernel. The other rows follow directly from `restrict_at_strong`.
For necessity one can use the indicators themselves.

This criterion is derived for the Levi compatibility in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, I.4.11(i), pp. 95–96.
It assumes ambient existence in the equivalence and gives no general
construction of the required cluster values without further hypotheses.
