# Construction on almost compact orbital quotients

`LeviChart.compactThetaExtension` proves
`LeviChart.CompactThetaExtensionStatement`, the conjunction of
`ExtensionStatement` and `RecursionExtensionStatement`. It supplies the
extension that Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VIII.1.5, printed p. 946 (PDF p. 386), leave to the reader,
with the multiplier law VIII.1.6(3), printed p. 948 (PDF p. 388), as the
characterizing property; source
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

Equalities of orbital classes are proved by `orbitalQuotient` from
`Endoscopy.SimultaneousTransferQuotient`: two classes with the same value
under every orbital form `eval i` are equal. Write
$\operatorname{ev}_i$ for `M.orb.almost.eval i`, $h_i$ for `M.orb.ht i`, and
$f_a$ for the compact slice `slice a f` of an almost compact test at height
$a$.

## Existence of the extension

`assemble_theta` produces, for each almost compact class $x$ of $G$, a class
$y$ with
$$
\operatorname{ev}_i(y)=\operatorname{ev}_i\bigl(T(\operatorname{component}_{p(h_i)}x)\bigr)
\quad\text{for all } i.
$$
Choose a representative $f$ of $x$. By `HeightChart.uniform_cut` all slices
of $f$ are bi-invariant under one compact open subgroup $K$ of $G$. The
hypothesis `UniformAlmostLevel` at $K$ gives a compact open subgroup $L$ of
$M$ and, for each height $y$ of $M$, an $L$-bi-invariant almost compact
representative $g_y$ of the image of $f_{p(y)}$. Slice $g_y$ at $y$. The
heights are invariant under the kernel of the height map
(`HeightChart.height_bi`), so all these slices are bi-invariant under
$L\cap\ker$. `HeightChart.glue` gives an almost compact test $u$ on $M$ whose
slice at each $y$ is the cutoff, by the indicator of $y$, of the slice of
$g_y$ at $y$. By the support law `OrbitalChart.atHeight`, the value at $i$ of
the class of $u$ is the value at $i$ of the slice of $g_{h_i}$ at $h_i$, that
is, of the class of $g_{h_i}$, which is the required one.

The private map `extendedTheta` sends $x$ to a chosen such class. It is
linear, because the displayed values are linear in $x$ and classes are
separated by their orbital values (`eval_extended` records the formula).
`extended_spec` checks the two conditions of `ExtendsTheta`.

* On compact classes: for a compact test $f$, the component at $p(h_i)$ of
  the almost compact class of $f$ is the class of the cutoff of $f$ by the
  indicator of $p(h_i)$. By `AlmostHeight` with this indicator, $T$ of that
  class has the same value at $i$ as $T$ of the class of $f$.
* The multiplier law: if $g=(b\circ h)f$, then $g_a=b(a)f_a$ for every height
  $a$ (`HeightChart.cut_point`), and linearity of $T$ and of
  $\operatorname{ev}_i$ gives the factor $b(p(h_i))$.

## Uniqueness and the value formula

`eval_any_extension` shows that any $U$ satisfying `ExtendsTheta` obeys the
value formula. Fix $i$ and put $a=p(h_i)$. The test `includeTest` $f_a$ is the
product of $f$ with the indicator of height $a$, so the multiplier law gives
$\operatorname{ev}_i(U(\mathrm{includeTest}\,f_a))=\operatorname{ev}_i(Ux)$.
The left side is $\operatorname{ev}_i(T[f_a])$ by agreement on compact
classes, and $[f_a]$ is the component of $x$ at $a$. With `eval_extended`
and separation of classes this proves that $U$ equals `extendedTheta`, which
gives existence, uniqueness and the formula of `ExtensionStatement`.

## The recursive row

The private predicate `Control` is the conjunction of `UniformAlmostLevel`
and `AlmostHeight`. It is preserved by the operations in VIII.1.5(1).

* `control_sub`: for a difference, intersect the two output subgroups and
  subtract the two representatives; the multiplier law is linear.
  `control_sum` iterates this over a finite sum.
* `control_comp`: for the composite of a compact map $c$ from $G$ to a Levi
  chart $L$ with a map $\theta$ on the compact classes of $L$ controlled for
  the height projection of $L$, apply the level bound `UniformLevel` of $c$
  and then the level bound of $\theta$. For the multiplier law, take a
  compact representative $g$ of $c(f)$. By `RespectsHeight` and
  `OrbitalChart.atHeight` the class of the cut of $g$ by $b\circ q$ has the
  same orbital values as $c$ of the cut of $f$ by $b$, so the two classes are
  equal. The multiplier law of $\theta$ for $b\circ q$ and the compatibility
  $q(p_L(y))=p(y)$ give the factor $b(p(h_i))$.

`recursion_extension` proves `Control` for each entry $\theta_j$ by
well-founded induction on the Levi order. The recursion writes $\theta_j$ on
compact tests as $\phi_j$ minus the sum over $i<j$ of
$\theta_i\circ{}^c\phi^j_i$. `control_sum` and `control_comp`, with the
hypotheses on $\phi_j$ and on the compact maps and the induction hypothesis
for $i<j$, give `Control` for $\theta_j$. The extension of each entry
then comes from the first part.
