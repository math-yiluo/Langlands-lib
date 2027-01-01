# A common normalizing test for the orthogonal lifts

Fix a rotation model and complex chart with continuous isomorphism and inverse. Use Haar measure on the norm-one group. Assume independent frame forms, a preconnected Cartan subgroup, the Cartan positive system hypothesis and a stable orthogonal section matching discrete data. The chamber gives the shifted weight.

`commonAverageTests` consists of smooth compactly supported tests $f$ with support on the locus of simple squares and integral one against every regular Weyl entry of the prescribed signature. Stability implies the vanishing of the last chamber weight, so the shifted weight is obtained from the strictly decreasing positive list `Chamber.descending`. The interpolation theorem with all target integrals equal to one proves `commonAverageTests_nonempty`. In particular the constant family with value $f$ belongs to `regularAverageTests`.

For orthogonal blocks, full signs and row extensions, `existsUnique_realizesRegular_common_iff` uses this same $f$ as the first argument of all ordinary averages. A unique family satisfying `RealizesRegular` exists precisely when for each oriented class $X$ there is a nonzero vector $v$ such that the following two conditions hold.

* The ordinary average $A_{X,v}(f,\cdot)$ admits a global density.
* For every second test supported on the regular elliptic locus, this average equals the integral of the second test against the regular Weyl entry indexed by the signs of $X$.

Indeed, use `existsUnique_realizesRegular_ordinary_iff` with the constant family of tests. Each space has a nonzero vector. By `rowLifts_nonempty` one can choose an initial family of lifts, so `traceAverage_eq` expresses the average as the same trace product for every nonzero vector in that space.

## Identifying a realizing family

Suppose $W$ realizes the regular comparison. The stable discrete data give the ordered presentation and the sign bijection in `realizesRegular_iff_of_stable`. The resulting trace restrictions give equality with the prescribed integrals on supported tests. In particular each negative component trace of $W$ equals one on $f$.

`eq_realizing_iff_trace_one` proves that another family $V$ equals $W$ precisely when all its negative component traces equal one on that test. The products of two traces in the same row are independent of the choice of lift. Taking $f$ as first argument therefore gives equality on every second test. Injectivity of the component trace and the equivalence with orthogonal lifts give equality of the families. This last characterization assumes that $W$ exists. It does not prove the analytic conditions on the ordinary averages.
