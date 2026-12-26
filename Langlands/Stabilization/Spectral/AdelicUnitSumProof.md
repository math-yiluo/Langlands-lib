# Outside fixed vectors and summation on tests with unit factors

`adelicUnitSum` proves `AdelicUnitSumStatement`, the ordered trace sum
used on the right of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, volume II, X.5.7 (1), p. 1215. The combination $a$
may have constituents ramified outside $V$. The module proves two
auxiliary theorems, `AdelicOmegaRep.unramified_of_integrated_ne_zero` and
`AdelicSpectrum.sum_at_test`. The argument follows.

## Exhaustion

The finite sets of places containing `ram` are eventually in the filter
`atTop`. The first assertion of `adelicUnitTest` applies to the levels
`K.L`. Its hypotheses are their compactness `K.compact`, the fact
`K.eventual` that each adelic point lies in $L_p$ at almost all $p$, and
the compactness `K.compact_outside ∅` of the omitted level for the empty
set. It gives `IsUnitOff K.L V f` for all sufficiently large $V$.
Combining the two eventual statements gives the first conjunct.

## Fixed vectors outside $V$

Fix $V$ with `IsUnitOff K.L V f`. Then $f$ is a function of the infinite
coordinates and of the coordinates at the places of $V$, multiplied by
the indicator of $\{y : y_p \in L_p \text{ for all } p \notin V\}$. A point
$x$ of the outside level `CanonicalSelectedTrace.outside K.L V` has
trivial infinite component and trivial coordinates at the places of $V$,
and $x_p \in L_p$ for $p \notin V$. So the private lemma
`outside_invariant` gives $f(xy) = f(y)$ for all $y$. The coordinates seen
by the inner function do not change. Each $L_p$ is a subgroup, so
$x_p y_p \in L_p$ if and only if $y_p \in L_p$.

`AdelicOmegaRep.unramified_of_integrated_ne_zero`: suppose
$\pi(f) \neq 0$ and choose $t$ with $\pi(f)t \neq 0$. Let $l$ be a
continuous linear functional. The defining property of the integrated
operator gives
$l(\pi(x)\pi(f)t) = \int f(y)\, l(\pi(xy)t)\,dy$. Left invariance of Haar
measure (`integral_mul_left_eq_self`) and $f(xy) = f(y)$ turn this
integral into $l(\pi(f)t)$. Continuous functionals separate points
(`SeparatingDual.eq_iff_forall_dual_eq`), so $\pi(x)\pi(f)t = \pi(f)t$.
Thus $\pi(f)t$ is a nonzero vector fixed by the outside level, which is
`UnramifiedOff K V`. This gives the second conjunct at every admissible
$V$.

## The inner sums

`AdelicSpectrum.sum_at_test` takes $V \supseteq$ `ram`, a test $f$ such
that every constituent with $\pi_i(f) \neq 0$ is unramified off $V$, and
an infinitesimal character $\nu$. For $c \mapsto$
`S.trace (S.part a V ν c) f` it proves finite support and the sum
`S.traceAt a ν f`. Let $b$ be the infinitesimal part of $a$ at $\nu$
restricted to the indices $i$ with `UnramifiedOff K V`. Every nonzero
$b_i$ has label $\nu$ and $a_i \neq 0$. So $b$ is semi-finite by
`isSemiFinite_of_single_label`, and it is unramified off $V$ by
construction. The second assertion of `adelicTestTypes` gives compact
types of the full level containing $f$. Then `hasSum_trace_parts` gives
the result for $b$. The parts of $b$ and of $a$ at $(\nu, c)$ coincide,
because `HasSphericalLabel` includes `UnramifiedOff`. The traces of $b$
and $a$ at $\nu$ also coincide. For an omitted index
$\pi_i(f) = 0 = 0 \cdot \pi_i(f)$, so its character at $f$ vanishes by
`character_of_integrated_smul`.

## The outer sum

By the inner sums each $\sum_c$ `S.trace (S.part a V ν c) f` equals
`S.traceAt a ν f`. The field `absolute` of `IsSemiFinite`, applied to
compact types of $f$ from `adelicTestTypes`, makes
$\nu \mapsto \lVert$`S.traceAt a ν f`$\rVert$ summable. In $\mathbb{C}$
absolute summability gives a sum. Its total is `S.trace a f`, which is
defined as $\sum_\nu$ `S.traceAt a ν f`.
