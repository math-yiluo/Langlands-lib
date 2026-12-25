# Proof of the compact class criterion for almost compact orbital classes

The module `Langlands.Stabilization.Local.CompactClassProof` proves
`OrbitalChart.CompactClassStatement` as the theorem
`Langlands.Stabilization.Local.OrbitalChart.compactClass`. The statement, in the module
`Langlands.Stabilization.Local.CompactClass`, is the compactness step of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.4.2 (printed p. 973), `moeglin-waldspurger-2016-twisted-stabilization-2`: an
almost compact orbital class whose orbital values vanish outside finitely many
heights is the class of a compactly supported test. The page `CompactClass.md`
explains the notation and how the statement relates to the source. The proof below
uses only the definitions of `HeightChart`, `OrbitalChart`, `Tests`,
`OrbitalChart.ofCompact` and `OrbitalChart.component` and the field
`OrbitalChart.atHeight`. It does not use `OrbitalChart.OrbitalExtensionStatement`.

Notation: $h$ is `D.height`, $1_{h=y}$ is the indicator `point y` of the height $y$,
$(b\circ h)\,g$ is `D.compactCut b g`, $\mathrm{ht}(i)$ is `O.ht i` and
$\langle i,\cdot\rangle$ is the orbital form `O.value i`. The field `atHeight` says
$\langle i,(b\circ h)\,g\rangle = b(\mathrm{ht}(i))\,\langle i,g\rangle$.

## Helper lemmas

All helper lemmas are private to the module.

* `tests_ext`: in the quotient `A.Q` of any family of tests `A : Tests`, two classes
  with the same value under every `A.eval i` are equal. A representative of $x-y$
  lies in every kernel of `A.orbital i`, that is, in `A.kernel`, so $x-y=0$.
* `slice_includeTest`: the slice at $y$ of a compact test $g$, viewed as an almost
  compact test, is $1_{h=y}\,g$. Both sides are the function
  $m\mapsto 1_{h=y}(h(m))\,g(m)$, so the identity holds by definition.
* `compactCut_apply`: $((b\circ h)\,g)(m) = b(h(m))\,g(m)$, by definition.
* `eval_ofCompact`: `O.almost.eval i (O.ofCompact c) = O.compact.eval i c`. For a
  representative $g$ of $c$ the left side is the value of
  $\langle i,\cdot\rangle$ on the slice of $g$ at $\mathrm{ht}(i)$, which is
  $1_{h=\mathrm{ht}(i)}\,g$ by `slice_includeTest`. By `atHeight` this value is
  $1\cdot\langle i,g\rangle$.
* `eval_component`: `O.compact.eval i (O.component y x) = point y (O.ht i) *
  O.almost.eval i x`. Let $f$ be an almost compact representative of $x$. If
  $\mathrm{ht}(i)=y$, both sides are the value of $\langle i,\cdot\rangle$ on the
  slice of $f$ at $y$. Otherwise the slice $f_y$ of $f$ at $y$ satisfies
  $1_{h=y}\,f_y=f_y$, checked pointwise because $1_{h=y}$ is idempotent. Then
  `atHeight` gives $\langle i,f_y\rangle = 1_{h=y}(\mathrm{ht}(i))\,\langle i,f_y\rangle
  = 0$.
* `finite_heights`: for a compact test $g$, the set $h(\operatorname{tsupport} g)$ is
  finite. Give $B$ the discrete topology. The height
  $h(m)=\mathrm{origin}+\mathrm{linear}(m)$ is locally constant by the field
  `HeightChart.loc`, hence continuous. The image of the compact support of $g$ is
  then a compact subset of a discrete space, hence finite
  (`IsCompact.finite_of_discrete`).

## Part 1: reconstruction (`reconstruct`)

Let $S$ be a finite set of heights and suppose $\langle i,x\rangle=0$ whenever
$\mathrm{ht}(i)\notin S$. By `tests_ext` it suffices to compare the values of $x$ and of
`O.ofCompact (∑ y ∈ S, O.component y x)` under each `O.almost.eval i`. By
`eval_ofCompact`, linearity and `eval_component`, the value of the second class is
$$\sum_{y\in S} 1_{\mathrm{ht}(i)=y}\,\langle i,x\rangle,$$
which `Finset.sum_ite_eq` reduces to $\langle i,x\rangle$ if $\mathrm{ht}(i)\in S$
and to $0$ otherwise. In the second case $\langle i,x\rangle=0$ by hypothesis, so
the two values agree in both cases.

## Part 2: the image of the compact classes

*Forward direction* (`vanish_of_compact`). Let $c$ be the class of a compact test
$g$ and let $S$ be the finite set $h(\operatorname{tsupport} g)$ from
`finite_heights`, as a `Finset`. Let $b$ be the indicator of $S$. Then
$(b\circ h)\,g=g$: on the support of $g$ the factor $b(h(m))$ is $1$, and off the
support $g(m)=0$ (`image_eq_zero_of_notMem_tsupport`). For an index $i$ with
$\mathrm{ht}(i)\notin S$, `eval_ofCompact` and `atHeight` give
$$\langle i,\texttt{O.ofCompact}\ c\rangle=\langle i,g\rangle=\langle i,(b\circ h)\,g\rangle
=b(\mathrm{ht}(i))\,\langle i,g\rangle=0.$$

*Reverse direction.* If the values of $x$ vanish outside a finite set $S$ of
heights, part 1 writes $x$ as `O.ofCompact` of the compact class
`∑ y ∈ S, O.component y x`, so $x$ lies in the range of `O.ofCompact`.

The theorem `compactClass` assembles part 1 and the two directions of part 2.
Its axioms are `propext`, `Classical.choice` and `Quot.sound`.
