# Regular elementary matching with the diagonal power section

`kpSectionCellTest` is an internal variant of the anti-genuine elementary
function of `KPRegularCellProjection`. It corrects the choice of lift in
that function. For a diagonal tuple $a$ put
\[
 d(a)=\operatorname{torusPairing}(H,c)(a,a)^{\binom n2}.
\]
With $s$ the cocycle section and $\iota$ the central injection,
`kpSectionCellCoefficient_mul` gives
$s(\operatorname{diag}a)^n=\iota(d(a))s(\operatorname{diag}(a^n))$.
The new function is $\varepsilon(d(a))^{-1}$ times
`kpProjectedRegularCellTest`, with the same counting-measure convention.
It remains anti-genuine.

`kpSectionCellMatch` gives `KPStarOrbitalMatch` with `kpRegularCellTest a`
for strictly increasing multiplicative valuations of $a$ in positive rank.
It assumes a nonarchimedean local field with a primitive $n$th root, nonzero
$n$ in the field, $n$ positive and prime to the residue characteristic, and
either the Hilbert pairing or its inverse. The untwisted cocycle has the
prescribed diagonal formula, and the determinant twist has normalized
integral splitting data. There is no parity restriction.

For $x$ in the ordinary cell, conjugate it by a cell subgroup element to a
diagonal with entries $b$ of the given valuations. Strictness also makes
$b^n$ regular. The diagonal star formula and conjugation equivariance
reduce membership of $\iota(d(a))x^*$ in the covered cell to the unit tuple
$a^{-1}b$. The diagonal section on powers is multiplicative and takes these
unit powers into the lifted subgroup. Conversely, projection and the power
criterion force membership in the ordinary cell. Injectivity of projection
on the covered cell gives uniqueness of the translate (`kpSectionCell_translate`).

Thus in the projection sum at $x^*$ only $d(a)$ can contribute. Its
character value cancels the correction, leaving the ordinary indicator
times the inverse Weyl factor at $\operatorname{diag}(a^n)$
(`kpSectionCellTest_star`). On the cell this Weyl factor agrees with that
of $x^n$. Both normalized functions vanish off the cell. The resulting
pointwise identity implies the orbital identity by
`kpHeckeIntegralIdentity_of_pointwise`.
