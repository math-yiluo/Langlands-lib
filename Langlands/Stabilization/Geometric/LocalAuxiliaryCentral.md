# The full height and central character on the auxiliary extension

Arthur, *A stable trace formula III. Proof of the main theorems*, p. 8
and §3, pp. 28–30, uses a character of the inverse image $\widetilde Z'$
of the prescribed centre. The auxiliary kernel $\widetilde C'$ is a
subgroup of $\widetilde Z'$. This module compares the test functions of
`LocalAuxiliaryHeight` with functions having compact support on the fibres
of a second, full height. It then imposes the character on the entire
inverse image.

## Height comparison

Let $\pi$ be the auxiliary projection, $h$ the supplied height factoring
through the stable parameter, and $D$ the full height chart upstairs.
`HeightComparison` specializes `FiniteComparison` of `LocalAuxiliaryValuation`
to these charts. It requires three geometric properties.

* Equality of full heights implies equality of projected heights.
* For each projected height $b$ there are finitely many full heights
  such that any $p$ with $h(p)=b$ can be moved to one of them by a
  translation in the auxiliary kernel.
* The linear part of $D$ has compact fibres on $\ker\pi$.

`FullHeight` is the exact condition where, in addition to
compactness on the kernel, $h(p)=h(q)$ holds exactly when $D(cp)=D(q)$
for some kernel element $c$. `FullHeight.toComparison` applies
`HeightComparison.of_exact` with a single representative above every
attained projected height and none above an empty fibre. This also gives
`FullHeight.mem_ac`, `FullHeight.mem_tests` and `FullHeight.mem_iff` by
specialization. In general `HeightComparison.saturation`
intersects the finite set with the full heights actually attained
over $b$. Translation in the kernel preserves $h$, and the first
property then gives the converse to the second for this smaller set.

`HeightComparison.mem_iff` proves that the tests for $h$ with the kernel
character are precisely the uniformly smooth tests with that character
and compact support on every $D$-fibre. In one direction, cover the
compact set containing the projected support of an $h$-slice by projections
of interiors of compact neighbourhoods. Openness and surjectivity give a
cover. A finite subcover bounds the support upstairs modulo $\ker\pi$
(`kernel_support`). Now `mem_ac_of_hasCompactSupportModulo` applies to
this slice and each nonempty $D$-fibre lies in a single such slice.

Conversely, on each $h$-fibre translate each nonzero point into one
of the finitely many selected $D$-fibres by a kernel element. The
inverse character preserves nonvanishing and projection is unchanged.
The projection of the finite union of their compact support bounds
therefore bounds the whole projected support. The common level is
preserved in both directions.

## Full central data and regular values

`FullCentre` specifies a subgroup $Z$ downstairs, centrality of its
inverse image and a unitary character there restricting to the given
kernel character. `FullCentre.tests` is `centralAc` for $D$ with these
full data. `toKernel` preserves the underlying function. `values` takes
its stable orbital classes on the projected height slices, and `orbital`
is the range of this map. Thus membership requires one representative
transforming under the full inverse image.

`eval_values` identifies evaluation at $p$ with the stable orbital sum
of `StableSpace` applied to the slice at $h(p)$, with its given measures
and discriminant. Translating the slice at $h(zp)$ back by $z$ gives the
inverse character times the slice at $h(p)$ since the heights shift by
the same amount at all points. In characteristic zero, applying
`CentralTranslation.stable_orbital` proves the corresponding transformation
law for regular values (`equivariant`).

The comparison uses the two chart hypotheses above. It does not construct
the logarithmic charts for a particular Levi or assert that every class in
the larger space with just the kernel character belongs to `orbital`.
