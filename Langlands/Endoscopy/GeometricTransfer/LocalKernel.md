# The kernel after localization

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.5.8 (pp. 136–138) use a common clopen cutoff to lift localized families
and then compute an annihilator. Here the
[equations on elliptic coordinates](Equations.md) permit a direct calculation
on the projected space, in fixed Haar coordinates.

`Diagram.Cuts` equips the stable spaces for relevant pairs and the auxiliary
spaces for irrelevant Levis with [cutoffs](Localization.md) over one space
$T$. It requires commutation with automorphisms and compatibility with both
kinds of restriction. The argument uses a zero-dimensional Hausdorff $T$,
a finite set $S\subseteq T$, coverage of the pairs, finite automorphism images
and a finite type of equations.

Write $Y$ for the elliptic test tuples, $I$ for `projected`, and
$N\subseteq Y$ for `ellAway S`, the tuples vanishing near $S$ in every
orbital coordinate. For each equation $k$ let $F_k$ be `equationMap k` and
$N_k$ the corresponding away subspace. `equation_project` proves
commutation with the common cutoff by passing it through restriction and
finite averaging. `ellAway_iff` characterizes $N$ by vanishing after a single
cut around $S$. Consequently $F_k N\subseteq N_k$.

`localized_image` proves the equality

$$
I+N=\bigcap_k F_k^{-1} N_k.
$$

Indeed the equations vanish on $I$. In the reverse direction choose a clopen
neighborhood of $S$ killing each $F_k y$ separately. Cut $y$ on the
intersection of these neighborhoods. All equations now vanish, so the cut
tuple lies in $I$. Its difference from $y$ lies in $N$ by idempotence.

Let $L$ have range $I$. `kernel_eq_relations` takes annihilators to give

$$
\ker L^* \cap N^\perp
  = \sum_k F_k^* N_k^\perp
  = \mathrm{relations}.
$$

The first equality uses the finite intersection formula and
[`annihilator_comap`](Transpose.md). The second uses the identification of
each $N_k^\perp$ with support on the prescribed fibers, followed by
`relations_eq_iSup`. `dualStable_supported` justifies the invariant and
noninvariant decomposition on those supported spaces. Thus all three
families in I.5.7(3)–(5) occur in the dual of the elliptic tuple space.
The conclusion is conditional on the cutoff data and the global image
equality. Identifying the fibers with the geometric classes of I.5.7 depends
on the realization of the parameter.
