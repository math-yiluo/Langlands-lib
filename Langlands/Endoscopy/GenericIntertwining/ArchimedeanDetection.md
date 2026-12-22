# Detecting an inducing comparison by compact moments

The passage to principal series in AGIKMS, arXiv:2410.13504v3, §2.6, pp. 52–53, motivates this construction for smooth induction. Consider inducing maps $a,b$ on the two sides of a Weyl lift $w$. To identify a refined target section $f$ with $b.j(v)$ it suffices to compare bounded linear forms on the original Hilbert space, even if the inducing map is continuous only on smooth vectors.

`InducingMap.tests` uses normalized Haar measure on the maximal compact $K$ of the target zero Levi. Choose a separating family $d_i$ of continuous linear functionals on the source coefficient space and a continuous linear equivalence $E$ to the target coefficient space. For each left-finite weight $t$ and index $i$, the test on $f$ is

$$\int_K t(k)\, d_i\big(E^{-1} f(k^{-1})\big)\,dk.$$

For $f=b.j(v)$, equivariance at the identity identifies this integral with `compactMoment` applied to $v$. Admissibility and continuity of `b.atOne` on smooth vectors give boundedness on the Hilbert space. If all tests agree, density of left-finite weights forces equality of the continuous scalar functions on $K$. Separation and determination of an induced section by its compact restriction then give $f=b.j(v)$. The assumed Whittaker compatibility of $b$ yields `InducingTests.detect`.

`continuous_read` deduces continuity of evaluation on the outer smooth induction from continuity of `a.atOne`. Each Lie derivative of the value at the identity is continuous by `continuous_derivative_one`. These derivatives give the coordinates for the topology on smooth vectors.

`tests_lifts` assumes the two inducing maps match at the identity under $E$ on each smooth source vector, with the same underlying vector smooth on the target side. Applying this to the translate by $w.\mathrm{levi}(m)^{-1}$ gives matching evaluations at $w.\mathrm{levi}(m)$ and $m$. The case $m=k^{-1}$ supplies every moment identity in `InducingMap.lifts`. Together with continuity of `a.atOne` and source Whittaker compatibility, this proves `Lifts` for every outer parameter. The inducing maps, their compatibility and the two Whittaker comparisons are inputs.
