# The image of the Levi transfer filter

Work over a nonarchimedean local field of characteristic zero. Fix a source Levi $M$ in $X$, a germ centre $D$ on $M$ with parameter value $c$, and a finite system `LeviTransfers` whose sum of dual transfers on stable geometric inputs has image `sourceGeom M`. For each datum $i$, take `StableFibres` with parameter $q_i$ on regular rows and a `FibreGermMap` to the source parameters. Thus $d_i$ is continuous, closed and finite on fibres, regular target rows determine the test quotient, and all rational matches have source value $d_i(q_i)$.

`GermTransferFilterStatement` first asserts that dual transfer $\tau_i$ takes `supportedOn` for $d_i^{-1}U$ into geometric distributions supported on $U$ for every set of source parameters $U$. Here `supportedOn` is the sum of the local dual spaces at the specified parameters.

Write $\Omega$ for the values attained on rational equisingular semisimple classes. `RationalGermCuts` requires, for each $a\in\Omega$, a finite family of rationally invariant clopen cuts which partition the fibre of $a$ on rational points. Each piece of the fibre must lie over a single rational equisingular semisimple class. The cuts may overlap outside the fibre.

Under this additional hypothesis let $K_i$ require support near $d_i^{-1}\{c\}$ and in $d_i^{-1}\Omega$. Let $B$ be the infimum of the pullbacks of these filters to tuples of stable geometric distributions. Let $N$ require support near $c$ and membership in `equisingularSupport L`, the sum of geometric spaces over rational equisingular classes. Each $\tau_i$ tends from $K_i$ to $N$, and
$$
  \operatorname{map}\Bigl(b\mapsto\sum_i\tau_i(b_i)\Bigr)B=N .
$$
Consequently a property holds eventually on the source precisely when it holds after transfer of sufficiently near tuples. The allowed target values are defined by inverse image. Identifying them geometrically on the targets and constructing the cuts are separate issues.

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.2.6, pp. 269–270, (5)–(7), choose lifts with matching semisimple support to define an endoscopic germ and compare decompositions. This statement supplements the lifting direction of `StableFibreGermChartsStatement` with the converse support implication for arbitrary nearby tuples. It addresses the passage to transferred inputs in the expansion of Arthur, *A stable trace formula III*, §3, p. 30, (3.3). The equality of filters alone gives no independence of a chosen decomposition for an arbitrary expression in the lifts.
