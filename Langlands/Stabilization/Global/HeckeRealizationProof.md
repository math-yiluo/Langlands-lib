# Spherical expansions and selected traces of the same radius forms

`heckeRealization` proves [HeckeRealizationStatement](HeckeRealization.md).
It is a deduction from the stated hypotheses and the lemmas of
`HeckeRealization`. In particular `HeckeRealization.Laws` is an input.
Its `displayed` field takes `bi`, `shell`, `convolution` and `types` from
the same input, together with the three separate hypotheses on unit sums,
level sums and regrouping.

## One form for all levels

Apply `displayed` to the chart $C$, the function-preserving map $e$ and the
spectrum $S$ with norms $N$ and coefficients $d$. Semi-finiteness follows
from `M.Realizes K S N d`. This gives complex linear forms $I_t$ on the full
test space with
$$
I_t(f) = \texttt{HeckeRegroup.piece}\;S\;N\;d\;t\;(e f)
$$
for every real $t$. For each $V\supseteq X.V$ use the prescribed display
$U=D(V,h_V)$, where $h_V$ witnesses this inclusion. The same application of
`displayed` gives `AtShell` witnesses for $I_t$ on $U$.

Apply `HeckeRealization.expands` at each $t$ and choose the resulting level
expansion $R_t$ together with its witnesses $Q_{t,V}$ of `AtShell`.
For a level test $f$, the entry of $Q_{t,V}(f)$ at a displayed pair
$a=(\nu,c)$ with `N.imaginarySize ν = t` is its partial trace on
$e(\mathrm{includeLevel}\,f)$. If $p(a)$ is the compatible family supplied
by $U$, the `mapDomain` identity gives
$$
 R_t(V,f)(b) = \sum_{a\in\operatorname{supp}Q_{t,V}(f),\;p(a)=b} Q_{t,V}(f)(a).
$$
Regrouping preserves the total, sends a uniform support bound to its finite
image and preserves the spherical eigenvalue because it is constant on each
fibre. These are the expansion properties in `ExpandsAt X.V`.

## Comparison on the prescribed display

For the same $Q_{t,V}$, `HeckeRealization.value` uses the origin comparison,
the equality of underlying test functions, inversion on the canonical
central subgroup and realization by $M$. It identifies the joint coefficient
of `levi C M r` at each pair of `joint C N U` on the shell with the
corresponding entry of $Q_{t,V}(f)$. This comparison takes place before
regrouping, so pairs with a common family keep their individual labels.

`HeckeRealization.at_radius` uses this equality and the separate main and
proper trace bounds at $U$. The fixed-radius comparison and the total in
`AtShell` then give the same sum, identifying $I_t$ on level tests with the
selected operator expression. The coefficient equality also transfers the
convolution law and bounds the contributing families by the image of the
finite support. This gives `AtRadius` for every real $t$ at every such $V$.

Finally $X.V\subseteq V$ holds eventually in the inclusion order and hence
frequently. At each of these levels the single display $D(V,h_V)$ works
simultaneously for every $t\geq 0$, which proves `HeckeOrigin.AtLevels`.
