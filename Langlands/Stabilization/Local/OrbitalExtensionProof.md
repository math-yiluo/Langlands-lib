# Gluing the orbital classes of compact outputs

`OrbitalChart.orbitalExtension` proves `OrbitalChart.OrbitalExtensionStatement`,
following the proof of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VIII.1.4(6), printed pp. 943–944 (PDF pp. 383–384),
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
There an almost compact $f$ is written as $\sum_Y f_Y$ by height, the
extension is forced to be $\sum_Y c\phi(f_Y)$ by the multiplier law (5),
and the sum lies in $I_{ac}$ because the proof of VIII.1.3 gives one
compact open subgroup of $M(F)$ for all the $c\phi(f_Y)$. Here
`UniformLevel` is that hypothesis on levels, and the sum is realized by
gluing representatives with `HeightChart.glue`.

All equalities of classes below are proved by `orbitalQuotient`: two classes
with the same value under every orbital form `eval i` are equal. Write $O_i$
for `eval i`, $h_i$ for `O.ht i` and $f_a$ for the compact slice
`C.slice a f` of an almost compact test.

## The two quotients

* `eval_ofCompact`: for a compact representative $\varphi$, the value of
  `ofCompact` at $i$ is $O_i(1_{h=h_i}\varphi)=1\cdot O_i(\varphi)$ by the
  support law `atHeight`. Hence `ofCompact` preserves all orbital values,
  and `ofCompact_injective` follows.
* `eval_component`: for a representative $f$ and an index with $h_i=y$,
  both sides are $O_i(f_y)$. If $h_i\ne y$, the slice $f_y$ is unchanged by
  the cutoff $1_{h=y}$, so by `atHeight` its value at $i$ is
  $1_{\{y\}}(h_i)\,O_i(f_y)=0$.

## Existence

`assemble` builds, for $f\in C^\infty_{ac}(G)$, a class $x$ with
$$
O_i(x)=O_i\bigl(T(f_{p(h_i)})\bigr)\quad\text{for all } i.
$$
By `HeightChart.uniform_cut` all slices of $f$ are bi-invariant under one
compact open $K$ of $G$. `UniformLevel` gives a compact open $L$ of $M$ and,
for each Levi height $y$, an $L$-bi-invariant compact representative $F_y$
of $T(f_{p(y)})$. `HeightChart.glue` produces an almost compact $g$ on $M$
whose slice at $y$ is $1_{h=y}F_y$, and $x$ is the class of $g$: by
`atHeight` its value at $i$ is $O_i(F_{h_i})$.

`extend` sends $f$ to a chosen such $x$; additivity and homogeneity follow
from the displayed formula (`eval_extend`) and linearity of $T$ and of the
slices. `extend_spec` checks the two conditions of `IsExtension`. For a
compact $\varphi$, the slice of `includeTest` $\varphi$ at $a$ is the cutoff
$1_{h=a}\varphi$, and `RespectsHeight` with $b=1_{\{p(h_i)\}}$ gives
$O_i(T(1_{h=p(h_i)}\varphi))=O_i(T\varphi)$, which is the value of
`ofCompact` $(T\varphi)$ by `eval_ofCompact`. For the multiplier law, if
$g=(b\circ h)f$ then $g_a=b(a)f_a$ by `HeightChart.cut_point`, and linearity
of $T$ and $O_i$ gives the factor $b(p(h_i))$.

## Uniqueness

`extension_unique`: let $U$ satisfy `IsExtension`, and fix $i$ with
$a=p(h_i)$. The test `includeTest` $f_a$ is $(1_{\{a\}}\circ h)f$, so the
multiplier law of $U$ gives
$O_i(U(\mathrm{includeTest}\,f_a))=1\cdot O_i(U f)$. The left side is
$O_i(\mathrm{ofCompact}(T f_a))=O_i(T f_a)$ by agreement on compact tests and
`eval_ofCompact`, which is the value of `extend` at $i$. Separation gives
$U=$ `extend`.
