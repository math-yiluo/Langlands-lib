# Bi-invariant square powers at the infinite places

Let $K$ be a number field, $v$ an infinite place and $K_v$ its completion
(`v.Completion`). This module shows that the positive local squares
$b^\sharp\star b$ of `KPTraceSquarePowers`, and all their convolution powers, are
invariant on both sides under the local maximal compact of $\mathrm{GL}_n(K_v)$ whenever
$b$ is. Combined with `exists_kpRadialBumpSquarePowers` of `KPTraceBiinvariantBumps`, it
gives square powers that detect a source spherical at infinity and are bi-invariant at
every infinite place.

Bi-invariance is the Library predicate `IsBiInvariant H f` of
`Langlands.HarmonicAnalysis.HarishChandraSchwartz.Basic`: $f(h_1gh_2)=f(g)$ for all
$h_1,h_2\in H$ and all $g$.

## The local maximal compact as a subgroup

`kpInfiniteCompactSubgroup n v` is the subgroup of $\mathrm{GL}_n(K_v)$ whose underlying set
is `kpInfiniteCompactAt n v` (`coe_kpInfiniteCompactSubgroup`,
`mem_kpInfiniteCompactSubgroup`, both by definition). That set consists of the $g$ whose
insertion at $v$, with $1$ at the other infinite places, lies in
`standardInfiniteCompact K n`; by `mem_kpInfiniteCompactAt_iff` it is $\mathrm O(n)$ at a
real place and $\mathrm U(n)$ at a complex place. It is a subgroup because insertion at
$v$ (`Pi.mulSingle v`) followed by the inverse of the coordinate isomorphism
`infiniteAdelicGLCoordinates K n` is multiplicative and `standardInfiniteCompact K n` is a
subgroup.

`isBiInvariant_kpInfiniteRadialBump`: the radial bump `kpInfiniteRadialBump n v C` is
bi-invariant under `kpInfiniteCompactSubgroup n v`. This restates
`kpInfiniteRadialBump_mul_mul`.

## Squares and their powers

Let $H$ be any subgroup of $\mathrm{GL}_n(K_v)$ and let $b$ be a compactly supported
continuous function on $\mathrm{GL}_n(K_v)$.

* `isBiInvariant_infiniteConjInvTest`: if $b$ is $H$-bi-invariant, so is
  $b^\sharp(x)=\overline{b(x^{-1})}$ (`infiniteConjInvTest`). Indeed
  $(kgk')^{-1}=k'^{-1}g^{-1}k^{-1}$ and $k^{-1},k'^{-1}\in H$.
* `isBiInvariant_kpLocalSquare`: for $n=r+1$ and any Haar measure $m$, if $b$ is
  $H$-bi-invariant, so is the square `kpLocalSquare v m b` $=b^\sharp\star b$. The
  convolution of two $H$-bi-invariant functions for a left-invariant measure is
  $H$-bi-invariant (`IsBiInvariant.convolution` of
  `Langlands.HarmonicAnalysis.HarishChandraSchwartz.Convolution`), and the square is the
  convolution `convolutionIntegral m` of $b^\sharp$ and $b$.
* `isBiInvariant_kpLocalSquarePower`: under the same hypotheses every power
  `kpLocalSquarePower v m b j` is $H$-bi-invariant. The proof is by induction on $j$:
  the power with index $0$ is the square (`kpLocalSquarePower_zero`), and the power with
  index $j+1$ is the convolution of the square with the power with index $j$
  (`kpLocalSquarePower_succ`).

## Bi-invariant square powers detecting a spherical source

`exists_kpBiinvariantSquarePowers`: assume the instance that the adele quotient of $K$ is
compact. Let the source `S` be spherical at infinity
(`IsCuspidalRealizationSphericalAtInfinity`), and let `m` be any family of Haar measures on
the local groups $\mathrm{GL}_{r+1}(K_v)$. Then there are radii $C_v>2(r+1)$ such that, with
$b_v$ = `kpInfiniteRadialBump (r+1) v (C v)`:

* `KPTraceLinearPowers S (kpSquarePowerKernel m hb) (haarScalarFactor ν δ)` holds, where $\nu$ is
  `leftHaarMeasure K (r+1)`, $\delta$ is `infiniteAdelicProductHaar K (r+1) m`, and `hb`
  is the smoothness of the bumps (`isSmoothInfiniteLocalTest_kpInfiniteRadialBump`); and
* for every infinite place $v$ and every $j$, the local power
  `kpLocalSquarePower v (m v) b_v j` is bi-invariant under
  `kpInfiniteCompactSubgroup (r+1) v`.

The radii are those of `exists_kpRadialBumpSquarePowers`; the second item follows from
`isBiInvariant_kpInfiniteRadialBump` and `isBiInvariant_kpLocalSquarePower`. The number
field may have real places.
