# Transport of the diagonal germ along a lift and the auxiliary expansions

The module `Langlands.Endoscopy.Weighted.AuxiliaryGermsReduction` concerns the
three conjuncts of [`AuxiliaryGermsStatement`](AuxiliaryGerms.md).

- `liftGermTransport : LiftGermTransportStatement.{u,v,s}` proves the first one.
- `auxiliaryExpansion_of` derives `AuxiliaryExpansionStatement.{u,v,e,s}` from
  `UniformCellsStatement.{u,v,s}` (a conjunct of `CentralSupportStatement`,
  [CentralSupport](CentralSupport.md)) and `EquisingularDiagonalStatement.{u,v,s,e}`
  (a conjunct of `EquisingularSlicesStatement`,
  [EquisingularSlices](EquisingularSlices.md)).
- `classGerm_of` derives `ClassGermStatement.{u,v,w,t,e,l,s,k}` from
  `AuxiliaryExpansionStatement.{u,v,e,s}` and
  `EquisingularDiagonalStatement.{u,v,s,e}`.

This file does not prove `UniformCellsStatement` or
`EquisingularDiagonalStatement`; they are hypotheses of the two reductions. The
other inputs are published theorems: `exists_germ`,
`eventually_eq_of_geometricAt` and `denseDetection` from
[`OrbitalGermProof`](OrbitalGermProof.md), and the finite dimension of the local
test quotients, the first half of `orbitalSupport.2.1`
(`FiberDimensionStatement`), from [`OrbitalSupportProof`](OrbitalSupportProof.md).

## Notation

Fix the data of `LiftGermTransportStatement`: a central element $x$, the
translated lift $L_x=$ `D.atCenter x`, the stable and auxiliary class maps $q$
and $p$, the class map $d$ and the locus $V$. Write $I_j=$ `B.eval j`,
$I'_i=$ `D.aux.eval i`, $\mathcal L=$ `classFilter q c` and
$\mathcal L'=$ `classFilter p (d c)`. A set belongs to $\mathcal L'$ if and only
if it contains $p^{-1}(W)$ for some neighborhood $W$ of $d(c)$, and similarly
for $\mathcal L$. For a test $f$ let $h_f$ be a stable test supplied by the
third clause of `Auxiliary.LocalLift`, so that
$(L_x\tau)(f)=\tau(h_f)$ for $\tau$ in the local stable dual
`geometricAt B 𝓛` and $(L_xI_j)(f)=I_j(h_f)$ for $j\in V$ near $c$.

## Transport along one lift

The private lemma `eval_mem_geometricAt` says that $I_j$ belongs to the local
dual at its own class `classFilter q (q j)`: every set of this filter contains
$j$, so $I_j$ kills every test vanishing eventually along it. The private lemma
`eventually_classFilter_subset` says that, if $d$ is continuous at $c$ and
$U\in\mathcal L'$, then the fiber $p^{-1}\{d(q(j))\}$ is contained in $U$ for
all $j$ near $c$. Indeed $U\supseteq p^{-1}(W)$ for a neighborhood $W$ of
$d(c)$, and $d(q(j))\in W$ eventually along $\mathcal L$.

* `Auxiliary.LocalLift.eventually_regularSpan`. The second clause of
  `Auxiliary.LocalLift` puts $L_xI_j$, for $j\in V$ near $c$, in the regular
  span over the fiber $p^{-1}\{d(q(j))\}$. By the preceding lemma this span lies
  in `regularSpan D.aux U` for every $U\in\mathcal L'$. This is the second
  assertion of `LiftGermTransportStatement`.
* `Auxiliary.LocalLift.eventually_mem`. If a subspace $P$ of auxiliary
  distributions contains $I'_i$ eventually along $\mathcal L'$, apply the
  previous item to $U=\{i\mid I'_i\in P\}$: then $L_xI_j\in P$ for $j\in V$ near
  $c$.
* `Auxiliary.LocalLift.map_geometricAt`, the first assertion. Let $\tau$ be in
  the local stable dual and $f$ a test vanishing eventually along
  $\mathcal L'$. The previous item for the kernel of evaluation at $f$ gives
  $(L_xI_j)(f)=0$, hence $I_j(h_f)=0$, for $j\in V$ near $c$. Detection by $V$
  gives $h_f\in$ `vanishing B 𝓛`, so $(L_x\tau)(f)=\tau(h_f)=0$.
* `Auxiliary.LocalLift.eventually_commute_apply`. Let $g$ and $g'$ be germs
  at $\mathcal L'$ and $\mathcal L$ and fix a test $f$. The subspace
  $\{\delta\mid g(\delta)(f)=\delta(f)\}$ contains $I'_i$ eventually along
  $\mathcal L'$ by the germ identity of $g$. For $j\in V$ near $c$ one obtains
  $$
  g(L_xI_j)(f)=(L_xI_j)(f)=I_j(h_f)=g'(I_j)(h_f)=\bigl(L_x\,g'(I_j)\bigr)(f),
  $$
  using the previous item, the lift identity at regular points, the germ
  identity of $g'$ at $h_f$ and the lift identity on the local stable dual,
  which contains $g'(I_j)$ by the range condition of $g'$. The neighborhood
  depends on $f$.

`liftGermTransport` removes this dependence. Both $g(L_xI_j)$ and
$L_x\,g'(I_j)$ lie in `geometricAt D.aux 𝓛'`: the first by the range condition
of $g$, the second by `map_geometricAt`. The local test quotient at
$\mathcal L'$ is finite dimensional by hypothesis, so
`eventually_eq_of_geometricAt` intersects the neighborhoods for lifts of a
finite basis of that quotient. This gives the equality of distributions
$g(L_xI_j)=L_x\,g'(I_j)$ for all $j\in V$ in one set of $\mathcal L$.

## Auxiliary expansions

`auxiliaryExpansion_of` takes `S : AuxiliarySlices D q V c`, detection of the
local stable quotient by $V$ and a stable germ $g'$ at $\mathcal L$.

1. **Cells.** `UniformCellsStatement` for the height `S.height` and the compact
   set $\{c\}$ gives a finite set $P$ of disjoint central cells and an open
   $U\ni c$ such that $P$ resolves every distribution in
   $\bigvee_{c'\in U}$ `geometricAt B (classFilter q c')`. The local stable dual
   at $c$ is the term $c'=c$. For $j$ with $q(j)\in U$, which holds along
   $\mathcal L$ since $U$ is an open neighborhood of $c$, the evaluation $I_j$
   lies in the term $c'=q(j)$ by `eval_mem_geometricAt`. So $P$ resolves the
   local stable dual and the nearby regular evaluations.
2. **Ordinary germs.** For every central $x$, `exists_germ` gives a germ $g_x$
   of `D.aux` at `classFilter S.p (S.d x c)`. `EquisingularDiagonalStatement`
   for `S.slices` at the class `S.d x c`, with hypothesis `S.regularity x`,
   gives Levi germs $H_x$ with diagonal $g_x$ that expand `D.ordinary` and
   vanish along that filter.
3. **Lift germs.** Take the points $P$, the filters
   `classFilter S.p (S.d x c)` and the terms $H_x$. For $x\in P$ the expansion
   and the vanishing are those of step 2. `liftGermTransport` for `S.lift x`
   gives the regular spans and the commutation
   $H_x.\mathrm{diagonal}(L_xI_j)=L_x\,g'(I_j)$. Its finite dimension
   hypothesis is the first half of `orbitalSupport.2.1` for the orbital space
   `S.O` at `S.d x c`.

The same stable germ $g'$ is used for every central point.

## Class germs

The private lemma `detects_classFilter` gives detection of
`classFilter q c` by a dense set $V$ when $q$ is continuous and the regular
evaluations of every test are continuous. The sets $q^{-1}(W')$ with $W'$ open
and containing $c$ form an open basis of this filter, and `denseDetection`
applies.

`classGerm_of` fixes an induced datum $P$, class data $H$ with `H.Slices`, and
a class $c$ with `Equisingular H.M (H.y c)`. The first part of `H.Slices` gives
Levi slices $R$ of `P.R` with `R.AtClass (H.d c)`; the equality `R.M = P.M` is
not used. `exists_germ` gives an ordinary germ $g$ at
`classFilter H.p (H.d c)` and a stable germ $g'$ at `classFilter H.q c`.
`EquisingularDiagonalStatement` for $R$ gives Levi germs $O$ with diagonal $g$
that expand `P.R` and vanish along `classFilter H.p (H.d c)`. With the topology
`H.topIndex` on `P.B.Index`, `detects_classFilter` applied to `H.q_cont`,
`H.eval_cont` and `H.dense` shows that `P.L.ambient` detects the local stable
quotient at $c$. For every node $n$, the second part of `H.Slices` supplies
`AuxiliarySlices (P.aux n) H.q P.L.ambient c`, and
`AuxiliaryExpansionStatement` gives lift germs $W_n$ that expand with the
stable germ $g'$ and whose terms vanish. The local comparison with ordinary
germs $O$, stable germ $g'$ and lifted germs $W_n$ satisfies
`LocalComparison.Expands` and `LocalComparison.Vanishes`. No finite dimension
hypothesis enters this step.

## Relation to the source

The statement page [AuxiliaryGerms](AuxiliaryGerms.md) gives the locations in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.4.5, of the comparison these results serve. The proof above works only with
the abstract local quotients, lifts and germs of the statements and uses no
property of specific groups.
