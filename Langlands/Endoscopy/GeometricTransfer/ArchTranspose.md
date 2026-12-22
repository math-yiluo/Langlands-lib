# Archimedean geometric transfer by transposition

This module treats one archimedean source component and one auxiliary
datum. We use the regular orbital quotients and the quotient topologies
of `ArchQuotients`. The source is the twisted group on $G(F)$ and the
target is given by auxiliary tests on $J(F)$ with projection
$\pi:J(F)\to H(F)$. The support conditions follow Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.5.2,
pp. 120–122 and I.5.5–7, pp. 130–134.

## Class parameters and support

`ArchIntegrals.Parameters` takes functions $r:G(F)\to P$ and
$s:H(F)\to Q$ with finite-dimensional real normed parameter spaces in
the localization results. They are intended to record semisimple
classes. The hypotheses specify smoothness of $r$ and $s\circ\pi$,
continuity of $s$, the required regular conjugacy invariances, and a
continuous map $n:Q\to P$ with $r(p)=n(s(\pi(\delta)))$ on matching
pairs. Every source fiber must be covered by finitely many rational
orbits. Identifying fibers with prescribed semisimple classes and
constructing these data for particular groups are separate geometric
questions.

`sourceAt` consists of continuous functionals on the invariant quotient
with finite rational orbit support and support in $r^{-1}(X)$.
`stableAt` uses the stable quotient, finite support in the parameters
downstairs and support in $(s\circ\pi)^{-1}(Y)$. Support in a set means
vanishing on the images of tests whose closed support misses that set.
For finite $X,Y$, `sourceAt_eq` and `stableAt_eq` reduce these spaces to
the respective prescribed support conditions. For the source, take the
finite union of the given orbit covers. On the target the fibers over
$Y$ themselves suffice. The space for $Y=\varnothing$ is zero.

## Transfer

Assume a continuous linear test transfer $L:I\to SI$ satisfying the
normalized row equations of `ArchMatching`, density of the matching
row indices, and continuity of each stable orbital function on the
regular locus. Let $X,Y$ be finite with $n(Y)\subseteq X$.

* `transfer_kernel` uses the invariant and stable cutoff theorems to
  express the two closed kernels by vanishing of regular germs.
  Pullback by $n$ gives `rows_near`, so the row equations preserve
  vanishing on the strongly regular locus. Density and continuity give
  `stable_detects` throughout the regular neighborhood. Continuity of
  $L$ then passes the inclusion to the closures.
* `transferOn` is the resulting map $d\mapsto d\circ L$ from `stableAt`
  to `sourceAt`. For a general geometric $d$, take a finite set $Y$
  witnessing its support. The choice $X=n(Y)$ gives finite rational orbit
  support for $d\circ L$, yielding `comp_geometric` and `transferAll`.
  This is the local descent argument of I.5.9, pp. 138–140, with
  continuity of transfer as an input.
* Fix the source Haar measure in the source orbital data and a Haar
  measure on $H(F)$ downstairs. Using `MeasuredTransfer`, `measuredTests`
  includes the measure lines of I.2.4, p. 35, and `transferGeom` includes
  their duals on the spaces with prescribed support. In those coordinates
  `transferGeom_pairing` proves
  $\langle\operatorname{transferGeom}(d),x\rangle
   =\langle d,\operatorname{measuredTests}(x)\rangle$
  by evaluating both coordinate maps. Compatibility of the chosen
  measures with a change of auxiliary data is outside this calculation.
