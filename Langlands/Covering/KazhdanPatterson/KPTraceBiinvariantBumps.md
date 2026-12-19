# Bi-invariant radial bumps at the infinite places

Let $K$ be a number field, $v$ an infinite place and $K_v$ its completion
(`v.Completion`), which is $\mathbb R$ at a real place and $\mathbb C$ at a complex one.
This module builds explicit smooth test functions on $\mathrm{GL}_n(K_v)$. They are real,
nonnegative, invariant on both sides under the local maximal compact, positive at $1$,
and supported in any prescribed neighbourhood of that compact. They are then plugged
into `exists_kpConcentratedSquarePowers` of `KPTraceConcentratedSquarePowers`.

## Complexification and the local maximal compact

`kpInfiniteComplexify n v` is the group homomorphism
$\Phi_v:\mathrm{GL}_n(K_v)\to\mathrm{GL}_n(\mathbb C)$ that applies the completion
embedding `extensionEmbedding v` to every entry (`kpInfiniteComplexify_val`).
`isClosedEmbedding_kpInfiniteComplexify`: it is a closed embedding. The completion
embedding is an isometry, hence a closed embedding; closed embeddings pass to matrices and
then to unit groups.

`mem_kpInfiniteCompactAt_iff`: $g$ lies in `kpInfiniteCompactAt n v` if and only if
$\Phi_v(g)$ is unitary. Here `kpInfiniteCompactAt n v` is the set of $g$ whose insertion at
$v$, with $1$ at the other infinite places, lies in `standardInfiniteCompact K n`. So the
theorem identifies it with the orthogonal group $\mathrm O(n)$ at a real place and the
unitary group $\mathrm U(n)$ at a complex place. The proof computes the mixed real and
complex coordinates (`archimedeanGLCoordinates`) of the insertion: the coordinate at $v$
is $g$ read in $\mathbb R$ or $\mathbb C$, and every other coordinate is the identity
matrix. `mem_standardInfiniteCompact_iff` asks for orthogonal real coordinates and unitary
complex coordinates. At a real place, a real matrix is orthogonal if and only if its image
in the complex matrices is unitary.

## The radial bumps

Let $h(T)=\|T\|_{\mathrm{HS}}^2+\|T^{-1}\|_{\mathrm{HS}}^2$ for $T\in\mathrm{GL}_n(\mathbb C)$
(`radialHeight 1`). Let $\chi$ be `Real.smoothTransition`, which vanishes on
$(-\infty,0]$ and is positive on $(0,\infty)$. For $C\in\mathbb R$,
`kpInfiniteRadialBump n v C` is the compactly supported continuous function
$$g\longmapsto \chi\bigl(C-h(\Phi_v(g))\bigr),$$
that is, `radialCutoff 1 C` composed with $\Phi_v$ (`kpInfiniteRadialBump_apply`). Its
support is compact because `radialCutoff 1 C` has compact support on
$\mathrm{GL}_n(\mathbb C)$ (`hasCompactSupport_radialCutoff_group`) and $\Phi_v$ is a
closed embedding. The module proves:

* `kpInfiniteRadialBump_nonneg`: the values are real and nonnegative.
* `kpInfiniteRadialBump_one_pos`: if $2n<C$ the value at $1$ is positive, since
  $h(1)=2n$ (`radialHeight_one`).
* `kpInfiniteRadialBump_mul_mul`: $b(kgk')=b(g)$ for $k,k'$ in `kpInfiniteCompactAt n v`.
  By `mem_kpInfiniteCompactAt_iff`, $\Phi_v(k)$ and $\Phi_v(k')$ are unitary, and
  `radialCutoff_mul_unitary` gives the invariance.
* `support_kpInfiniteRadialBump`: the support lies in $\{g : h(\Phi_v(g))<C\}$.
* `continuous_kpInfiniteHeight`: $g\mapsto h(\Phi_v(g))$ is continuous.
* `exists_kpInfiniteRadialBump_support`: for every open $W$ containing
  `kpInfiniteCompactAt n v` there is $C>2n$ with the support of the bump inside $W$.
  Let $C_0=2n+1$ and $D$ the part of the closed support of the bump with radius $C_0$
  outside $W$. Then $D$ is compact. On $D$ the height exceeds $2n$, because height at most
  $2n$ forces a unitary matrix (`unitary_of_radialHeight_le`), hence a point of the
  compact, hence of $W$. If $D$ is empty take $C=C_0$. Otherwise take $C$ the minimum of
  $C_0$ and the minimum of the height on $D$. A point of the support for $C$ that lies
  outside $W$ has height below $C\le C_0$, so it lies in $D$, and its height is at least
  $C$, a contradiction.
* `isSmoothInfiniteLocalTest_kpInfiniteRadialBump`: the bump is a smooth local test
  (`IsSmoothInfiniteLocalTest`). In the real coordinate at a real place, it is
  `radialCutoff 1 C` composed with the real-linear inclusion of real into complex
  matrices. In the complex coordinate at a complex place, it is `radialCutoff 1 C`
  itself. In both cases `contDiff_radialCutoff` gives smoothness.

## Square powers of bumps detecting a spherical source

`exists_kpRadialBumpSquarePowers`: assume the instance that the adele quotient of $K$ is
compact. Let the source `S` be spherical at infinity
(`IsCuspidalRealizationSphericalAtInfinity`), and let `m` be any family of Haar measures
on the local groups $\mathrm{GL}_{r+1}(K_v)$. Then there are radii $C_v>2(r+1)$ such
that, with $b_v$ = `kpInfiniteRadialBump (r+1) v (C v)`,
`KPTraceLinearPowers S (kpSquarePowerKernel m hb) (haarScalarFactor ν δ)` holds. Here $\nu$ is
`leftHaarMeasure K (r+1)` and $\delta$ is `infiniteAdelicProductHaar K (r+1) m`. So the
tensors of the convolution powers of the local squares $b_v^\sharp\star b_v$ form a
scaled power family, and the initial tensor acts nontrivially on the infinite factor of
the source. The number field may have real places.

The proof takes the open neighbourhoods $W_v$ of the local maximal compacts given by
`exists_kpConcentratedSquarePowers`. It chooses $C_v$ by
`exists_kpInfiniteRadialBump_support` and checks the hypotheses of that theorem with
`kpInfiniteRadialBump_nonneg` and `kpInfiniteRadialBump_one_pos`.

The bumps are invariant on both sides under the local maximal compacts
(`kpInfiniteRadialBump_mul_mul`). The module does not state the corresponding invariance
of the squares or of their convolution powers.
