# Lifting a split kernel in a prescribed height range

Fix a positive rank $n$ and a number field $K$. Write $d$ for the logarithm
of the determinant norm at infinity divided by $n$. For every neighbourhood
$U$ of any $s\in\mathbb R$, `isKPSplitKernel_iff_exists_supported` identifies
the image of `kpArchSplitAverage` on smooth compact tests supported in
$d^{-1}(U)$ with all smooth kernels compact modulo and invariant under the
positive split centre, as defined by `IsKPSplitKernel`.

The forward construction `IsKPSplitKernel.cutoff` multiplies the invariant
kernel $f(g)$ by $b(d(g))$, with $b$ a smooth bump divided by its integral.
To prove smoothness of $d$, use the archimedean determinant factor of
`HeckeCharacter.normPower K 1`. Its real part is the infinite determinant
norm by the formula for the determinant of an infinite idele inclusion.
This norm is strictly positive, so its real logarithm is smooth.
`IsKPSplitKernel.compact_height_mul` gives compact support. The support
lies over the closed ball of outer radius of the bump, which can be made
to fit in $U$.

Translation by a scalar with log idele norm $t$ fixes $f$ and adds $t$ to
$d$. Integration in $t$ thus gives $f(g)$ exactly by translation invariance
and normalization of the bump. The converse is `isKPSplitKernel_average`.
This construction is a right inverse to the split average for each choice
of bump.
