# Transport and central shifts for a single auxiliary matching

`Langlands.Endoscopy.Weighted.Unramified.auxiliaryRows` proves
[`AuxiliaryRowsStatement`](AuxiliaryRows.md). The transport half,
`auxiliaryTransport`, uses only the data of `AuxiliaryRows` together with
`OrbitalGerm.denseDetection`. The shift half, `auxiliaryShift_of`, takes
`ShiftedCellsStatement` of [`CentralSupport`](CentralSupport.md) as a
hypothesis for the common finite set of central cosets; `auxiliaryRows_of`
assembles both halves from that hypothesis, and `auxiliaryRows` supplies it by
the theorem `shiftedCells` of [`CentralSupportProof`](CentralSupportProof.md).

Notation follows the page of the statement: $B$ and $A$ are the stable and
auxiliary test presentations with class maps $q$ and $p$, $V$ is the dense
regular locus, $m$ the matching, $T$ the test transfer, $d$ the class map of
the matching, $z_x$ the orbital test translation of the central element $x$
and $s_x$ its action on classes. Write $W_c$ for
`vanishing B (classFilter q c)`; the local dual at $c$ is its annihilator.

## Auxiliary lemmas

Four facts about orbital translations and local duals, stated for an arbitrary
test presentation, are proved in the namespace `Langlands.Endoscopy.Weighted`.

* `geometricAt_le_geometric`: each local dual lies in the sum of all of them.
* `eval_mem_geometricAt`, `eval_mem_geometric`: the evaluation at an index $j$
  lies in the local dual at its own class $p(j)$. A test in $W_{p(j)}$
  vanishes at all indices in $p^{-1}(U)$ for some neighborhood $U$ of $p(j)$,
  and $j$ is one of them.
* `OrbitalTranslation.onDist_mem_geometric`: if a translation moves classes by
  a continuous map $\sigma$, its transpose preserves the sum of local duals.
  By `Submodule.map_iSup` it suffices to treat each local dual, and
  `OrbitalTranslation.onDist_local` sends the local dual at $c$ into that at
  $\sigma(c)$.
* `OrbitalTranslation.onDist_eval` rewrites `eval_onTests` as
  $a^*(\mathrm{eval}_i)=\mathrm{factor}(i)\,\mathrm{eval}_{\mathrm{index}(i)}$.
  `OrbitalTranslation.onDist_comm`: if the raw test translations commute,
  their descents to the quotient tests commute, and so do the transposes;
  on a class $[f]$ both sides are $\delta$ of the class of the two
  composites, which agree.

## Transport of the geometric dual

`AuxiliaryRows.dualMap_mem_geometricAt`: $T^*$ sends the local dual at $c$
into the local dual at $d(c)$. The matched invariants and continuity of $d$
give `rowsNear_of_invariants`, and `detects_of_invariants` with
`denseDetection` shows that the matching regular set, which contains the dense
set $V$, detects $W_c$; here the continuity of $q$ and of the regular
evaluations is used. Then `RowsNear.transfer_vanishing` sends a test vanishing
near $d(c)$ to one in $W_c$, which every element of the local dual at $c$
kills. Summing over $c$ (`dualMap_mem_geometric`), $T^*$ maps the geometric
dual of $B$ into that of $A$.

`AuxiliaryRows.atCenter_eq`: for $\delta$ in the geometric dual of $B$, the
field `lift` gives $D.\mathrm{lift}(\delta)=T^*\delta$, which is geometric,
so the field `translate` gives
$D.\mathrm{atCenter}(x)(\delta)=z_x^*T^*\delta$. With
`onDist_mem_geometric` for $z_x$, whose class action $s_x$ is continuous by
the field `cont` and compatible with $p$ by the field `classes`, the
translated lift is again geometric (`atCenter_mem_geometric`).

`AuxiliaryRows.localLift` proves `Auxiliary.LocalLift` at every class $c$
with class map $s_x\circ d$:

* continuity of $s_x\circ d$ at $c$ is the continuity of the two maps;
* for $j\in V$, the evaluation at $j$ is geometric, so its translated lift is
  $z_x^*T^*\mathrm{eval}_j$. By `OrbitalGerm.dualMap_eval`, $T^*\mathrm{eval}_j$
  is the finite row $\sum_i m_{j,i}\,\mathrm{eval}_i$, and
  $z_x^*\mathrm{eval}_i$ is a multiple of $\mathrm{eval}_{z_x(i)}$. For $i$ in
  the support of the row, $p(z_x(i))=s_x(p(i))=s_x(d(q(j)))$ by the fields
  `classes` and `matched`, so the translated lift lies in the regular span of
  $p^{-1}(s_x(d(q(j))))$;
* the representative of a test $f$ on $A$ is $h=T(z_x f)$: for every geometric
  $\tau$, in particular for the local dual at $c$ and for the evaluations at
  $j\in V$, $D.\mathrm{atCenter}(x)(\tau)(f)=\tau(T(z_x f))$ by
  `atCenter_eq`.

`auxiliaryTransport` collects these: the first conclusion rewrites the lift
on the local dual at $c$ by $T^*$ and applies `dualMap_mem_geometricAt`.

## Central shifts

`auxiliaryShift_of` fixes a torus parameter family $b_t$ with class action
$\sigma_t$, an `AuxiliaryMotion` with auxiliary shifts $a_t$, and a geometric
$\delta$.

* The translated lift $D.\mathrm{atCenter}(x)(\delta)$ is geometric, hence
  supported on finitely many rational orbits of the auxiliary orbital space
  (`OrbitalSpace.finiteOrbitSupport`, which uses that the class space of
  `AuxiliaryRows` is Hausdorff, locally compact and totally disconnected).
  The field `covers` places it in the span of the descent diagram.
* $b_t^*\delta$ is geometric by `onDist_mem_geometric`. For $t$ near one the
  row relation `TranslatedRows` holds with multiplier one and $z_x$ commutes
  with $a_t$ on raw tests. Then `atCenter_eq` on $\delta$ and $b_t^*\delta$,
  `TranslatedRows.dualMap` (density of the matching regular set and continuity
  of the evaluations give $T^*b_t^*=a_t^*T^*$) and `onDist_comm` give
  $$
    D.\mathrm{atCenter}(x)(b_t^*\delta)=z_x^*a_t^*T^*\delta
     =a_t^*z_x^*T^*\delta=a_t^*\,D.\mathrm{atCenter}(x)(\delta).
  $$
* `ShiftedCellsStatement`, applied to the height `R.height`, the filter of
  neighborhoods of one on the torus, the shifts $b_t$ and their class actions
  $\sigma_t$, gives one finite family $P$ of disjoint central cosets
  resolving $\delta$ and $b_t^*\delta$ for $t$ near one. With the descent
  diagram of the motion, the lifted shifts $a_t^*$, the field `ordinary` for
  `WeightedDescent.Realizes`, and the two previous points at each $x\in P$,
  this is `Auxiliary.ShiftData`.

The source is C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1 (2016), II.4.2–8, pp. 301 ff., as described on the
page of the statement; the Lean proof follows the derived matching
formulation of that page.
