# Detecting a regular power by pointwise matching tests

Write $S$ for the corrected star and $\Delta$ for the Weyl factor. `KPSectionPointwisePair` requires invariance of $f$ under scalar $n$th roots of unity and the identity

$$\Delta(y^n)\sum_{a\in\mu_n}u(\iota(a)S(y))\epsilon(a)=\Delta(y)f(y)$$

whenever $y^n$ is regular semisimple. Here $u$ is the test before averaging over the coefficients of the cover.

`exists_kpSectionPointwisePair` constructs such a pair of Schwartz–Bruhat functions at any $x$ with regular semisimple $x^n$, under the Hilbert pairing and diagonal cocycle laws in characteristic zero. The linear test detects $x$ in the sense of `KPSectionDetectsAt`. The unaveraged test $u$ may be supported inside any given neighborhood of $S(x)$ with regular projected support.

The construction takes the indicator of a compact clopen set given by `exists_kpSectionOrbitChart` and its `kpStarPullback`. Regular projected support and continuity of the star on regular powers give the test property for the pullback. On regular powers, scalar invariance follows from `kpStar_scalar_root` and invariance of the Weyl discriminant. At other points the pullback vanishes, since the projection of each summand is the power.

On the conjugacy class of $x$ only the identity coefficient can contribute to the sum, by separation in the chart. Therefore the pullback takes just the possible values zero and $\Delta(x^n)/\Delta(x)$, and takes the latter, nonzero value at $x$. This proves detection by `kpSectionDetectsAt_of_constant`.
