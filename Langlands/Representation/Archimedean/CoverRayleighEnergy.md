# Energy and the power estimate for the compact Frobenius test

Let $j$ include the compact-finite smooth module in the Hilbert space of
an irreducible unitary representation of a finite central cover. For a Lie
algebra basis $Y$ the quantity `rayleighEnergy` is
$\sum_i\|jU_{Y_i}v\|^2$, with $U_X=i\,d\pi(X)$. Write $J$ for the compact
Frobenius test of a Jacquet eigenquotient at a minimal parabolic pair.

For an adapted basis and a fixed energy bound $B$, the mean value estimate
along a lifted exponential gives

$$\|\pi(\exp X)jv-jv\|\le\|jU_Xv\|
\le \sum_i |Y^i(X)|\sqrt B.$$

The derivative has constant norm by unitarity, and the second estimate uses
`coverRayleighOp_eq_sum` and the basis coordinates $Y^i$. Near the identity,
the base exponential chart gives a small logarithm upstairs by local
injectivity of the covering projection. The right side is continuous and
vanishes at zero. Thus one neighborhood in the covered maximal compact
group gives displacement at most $1/4$ on the whole bounded-energy family.

The normal operator $T$ of the test is injective by positivity and
`rayleighTest_injective`. It is surjective because `exists_coverCompactFinite_block`
provides finite-dimensional invariant spaces containing every vector.
Consequently $jT$ has dense range. The identity
$\langle jTu,jv\rangle=\langle Ju,Jv\rangle$ permits application of
`exists_test_bound_smallDisplacement`. This proves
`exists_rayleighTest_lower_bound`, a positive uniform lower bound for
$\|Jv\|^2$ on the unit vectors of energy at most $B$.

Assume inner type. The lower bound supplies the bounded-energy hypothesis of
`exists_power_bound_of_weakRayleighTranslates`. The other inputs are the
scalar central action, the almost symmetry estimate, spectral expansion,
Laplacian symmetry in the test pairing, density for the positive pencil and
weak translation identities. Identifying the real and complex powers by
induction gives `exists_rayleighTest_power_bound`. For some natural $m$ and
$C>0$, with $\Delta=\sum_i U_{Y_i}^2$, it asserts

$$\|jv\|\le C\|J(1+\Delta)^m v\|$$

for every compact-finite smooth vector.
