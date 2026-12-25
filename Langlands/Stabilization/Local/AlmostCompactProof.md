# Compact height slices and a common level

`HeightChart.almostCompact` proves `HeightChart.AlmostCompactStatement`, the
decomposition of almost compact functions by height used in the proof of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.1.4(6), printed pp. 943–944 (PDF pp. 383–384),
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
On p. 943 the space $C^\infty_{ac}$ is described by the condition that
$f(b\circ\tilde H)$ be compactly supported for every finitely supported $b$;
on p. 944 the proof of (6) writes $f=\sum_Y f_Y$ with $f_Y$ supported on the
fibre of height $Y$, and uses one compact open subgroup for all $f_Y$.
The three parts of the statement make these steps precise.

Throughout, $h$ is `D.height`, $H$ is `D.linear` and $1_{h=y}f$ is the slice
`D.cut (point y) f`.

## Helper lemmas

* `height_bi`: by additivity of $H$, $h(kgl)=h(g)$ for $k,l\in\ker H$
  (the open subgroup `D.kernel`).
* `cut_point`: $1_{h=y}\,(b\circ h)f=b(y)\,1_{h=y}f$, checked pointwise.
* `cut_finite`: if $b$ has finite support then
  $(b\circ h)f=\sum_{y\in\operatorname{supp} b} b(y)\,1_{h=y}f$, again
  pointwise, according to whether $b(h(g))$ vanishes.
* `slice_apply`, `slice_includeTest`, `cut_apply`, `compactCut_apply`
  unfold the definitions.

## The three parts

1. *Finite cutoff criterion.* If every slice is Schwartz–Bruhat then so is
   every finite cutoff, by `cut_finite` and closure of
   `schwartzBruhatSubmodule` under finite linear combinations. Conversely,
   the slice $1_{h=y}f$ is the cutoff by `point y`, whose support is
   contained in $\{y\}$.
2. *All multipliers, one level* (`uniform_cut`). Let $K$ be a compact open
   subgroup for which $f$ is bi-invariant and put $L=K\cap\ker H$, compact
   open because $\ker H$ is open, hence closed. By `height_bi`, $L$ fixes
   $(b\circ h)f$ on both sides for every $b$, including $b$ of infinite
   support. By `cut_point` the slice at $y$ of $(b\circ h)f$ is $b(y)$ times
   the slice of $f$, so it is Schwartz–Bruhat, and $(b\circ h)f$ lies in
   `D.ac`.
3. *Gluing* (`glue`). Given compact tests $F_y$ bi-invariant under a common
   $K$, set $f(g)=F_{h(g)}(g)$. With $L=K\cap\ker H$ as before, both the
   index $h(g)$ and the value of $F_{h(g)}$ are unchanged under
   $g\mapsto kgl$ for $k,l\in L$, so $f$ is $L$-bi-invariant. Its slice at
   $y$ equals the cutoff $1_{h=y}F_y$, which is a compact test; this gives
   existence. For uniqueness, evaluate the required slice identity of any
   solution at $g$ with $y=h(g)$: it forces the value $F_{h(g)}(g)$.
