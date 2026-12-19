# Concentrated nonnegative tests detecting a spherical source

Let $K$ be a number field and $G_\infty=\mathrm{GL}_{r+1}(K\otimes\mathbb R)$, with
coordinates $x=(x_v)_v$ indexed by the infinite places through
`infiniteAdelicGLCoordinates`.

## The local maximal compacts

`kpInfiniteCompactAt n v` is the set of $k\in\mathrm{GL}_n(K_v)$ whose insertion at $v$,
with $1$ at the other infinite places, lies in `standardInfiniteCompact K n`. That
subgroup is the product of the orthogonal groups at the real places and the unitary
groups at the complex places. So mathematically `kpInfiniteCompactAt n v` is the
orthogonal group $\mathrm O(n)$ or the unitary group $\mathrm U(n)$ in the coordinate at
$v$. The module does not prove this identification; it uses only the definition and
proves the following:

* `symm_mem_standardInfiniteCompact`: an element whose coordinates all lie in the local
  compacts lies in `standardInfiniteCompact`. It is the product of its insertions
  at the individual places, and these lie in the subgroup.
* `isCompact_kpInfiniteCompactAt`: the local set is closed (the inverse image of a closed
  subgroup) and lies in the image of `standardInfiniteCompact` under the projection to
  $v$, so it is compact.
* `exists_kpInfiniteCompactAt_nhds`: for an open $U\supseteq$ `standardInfiniteCompact`
  there are open $W_v$ containing the local compacts such that every $y$ with all
  coordinates $y_v\in W_v$ lies in $U$. The product $C=\prod_v$ `kpInfiniteCompactAt n v`
  is compact and lies in the open set read off from $U$ in coordinates. Hence there is a
  neighbourhood $V$ of $1$ with $CV$ inside it (`compact_open_separated_mul_right`). Choose
  neighbourhoods $t_v$ of $1$ with $\prod_v t_v\subseteq V$ and take
  $W_v=K_v\cdot\operatorname{int} t_v$.

## Detection by positivity

`exists_positive_detection_nhds` concerns a unitary representation $\pi$ with integrated
operators $T(g)=\int g(y)\pi(y)\,d\nu(y)$ for the Haar measure $\nu$ of
`leftHaarMeasure K (r+1)`, and a nonzero vector $x$ fixed by `standardInfiniteCompact`.
Then $U=\{y : \operatorname{Re}\langle x,\pi(y)x\rangle>0\}$ is open and contains that
compact. Let $g$ be a smooth compactly supported test with real nonnegative values,
positive at $1$ and supported in $U$. Then $\operatorname{Re}\langle x,T(g)x\rangle$ is
the integral of a continuous nonnegative function that is positive at $1$. So it is
positive and $T(g)\neq0$.

## Squares of tensors

`kpSquarePowerKernel_ne_zero_of_tensor`: let $b_v$ be smooth compactly supported local tests
and $T$ the integrated operators of a unitary representation of $G_\infty$. Suppose
$T$ of the tensor $\bigotimes_v b_v$ (`archimedeanSmoothTensor`) is nonzero. Then
$T$ of the tensor of the local squares $b_v^\sharp\star b_v$ (`kpSquarePowerKernel m hb 0`)
is nonzero. Its integrated operator for the product measure
`infiniteAdelicProductHaar K (r+1) m` is $A^*A$, where $A$ is the integrated operator
of $\bigotimes_v b_v$ for that measure
(`integratedIsometricAction_archimedeanPositivePower`). Both measures are positive
multiples of $\nu$ by uniqueness of Haar measure, and $A^*A=0$ forces $A=0$.

## Main result

`exists_kpConcentratedSquarePowers`: let $K$ be any number field (real places are
allowed), assume the instance that the adele quotient is compact, and let the source `S`
be spherical at infinity (`IsCuspidalRealizationSphericalAtInfinity`). Then there are open sets $W_v$ containing
`kpInfiniteCompactAt (r+1) v` with the following property, for every family `m` of Haar
measures at the infinite places. Let the local tests $b_v$ be smooth, compactly
supported, real and nonnegative, with $b_v(1)>0$ and support in $W_v$. Then
`KPTraceLinearPowers S (kpSquarePowerKernel m hb) (haarScalarFactor ν δ)` holds, where
$\delta$ is `infiniteAdelicProductHaar K (r+1) m`. That is, the tensors of the
convolution powers of the local squares form a scaled power family, and the initial
tensor acts nontrivially on the infinite factor of the source.

The proof applies `exists_positive_detection_nhds` to the infinite factor of the source
with its spherical vector (`kpLinearInfiniteRepresentation_spherical`). It then takes
the $W_v$ of `exists_kpInfiniteCompactAt_nhds` for the resulting $U$. The tensor
$\prod_v b_v(y_v)$ is real, nonnegative and positive at $1$, and its support lies in $U$.
So its operator is nonzero, and `kpSquarePowerKernel_ne_zero_of_tensor` gives nonvanishing for
the square. The power family is `kpSquarePowerKernel_isScaledPowerFamily`.

Beyond smoothness, nonnegativity, positivity at $1$ and support in $W_v$, the theorem
places no condition on the local tests (no invariance is required or provided).
