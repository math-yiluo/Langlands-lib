# Exact interpolation of finitely many regular orbital integrals

For the regular orbital coordinates used in Arthur, *A stable trace formula
III. Proof of the main theorems*, §3, pp. 39–41, (3.10)–(3.12′), one can
pass from smooth functions compactly supported modulo the centre to Hecke
tests of finite compact type while preserving any **finite** list of values.
This is a consequence of compact group interpolation and uniform support
on regular orbits.

Fix the central data, the finite set of places containing all infinite
places, and a choice $K$ of maximal compact subgroups at infinity. A
`RegularArgument` consists of a lift strongly regular at each place and a
quotient measure in its component of the height domain. Its `eval` is the
ordinary integral. Given a smooth function with the prescribed central
law and compact support modulo the centre, `interpolate_family` produces
one Hecke test with the same ordinary integrals on a finite family of such
arguments. Components and measures may vary. The result imposes no
simultaneous equality on an infinite family.

## Proof

Write $r(q)$ for the orbit map in the given component. For a pair
$p=(l,r)$ of compact variables consider $f(l^{-1}r(q)r)$. This pullback
is continuous jointly. For `uniform_support`, let $C$ be a compact set of
representatives for the support in that component. At a nonzero value,
$r(q)$ belongs to a central translate of $K C K$. Centrality moves the
central factor past $l$. The estimate `height_bound` and closedness of
the orbit embedding therefore give a single compact subset of the quotient
containing all the nonzero loci as $p$ varies.

Integrating first in $q$ gives the continuous function `moment` of the
compact variables. Its value at one is the original orbital integral.
Multiplication by a continuous weight leaves the joint integrand compactly
supported, so Fubini identifies the orbital integral of the compact average
with the weighted integral of `moment`. On each component, apply
`interpolate_one` from `HeckeInterpolation` to the finite list of these
continuous functions. The resulting weight has finite translation span
and reproduces their values at one. `average_mem` supplies the smoothness,
central law, support and finite compact type of the average. Finally,
partitioning the finite set of arguments by component gives the stated
simultaneous interpolation.
