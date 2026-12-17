# Nonvanishing from the sorted standard module

This is the operator step in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §3.3, Lemma 3.3.1, p. 69. It isolates the nonvanishing
before corestriction to the image and generalizes the second step of the
composition to any permutation for which the normalized value exists.

## Order convention

Let \(D\) be the first block shape, with untwisted representations \(\pi_i\)
and complex exponents \(s_i\). The label \(r(i)\) is the position in the
first list of the block at position \(i\) in the second list. Under the
`permutedBlocks` convention the second list is therefore
\((r^{-1}D,r^{-1}\pi,r^{-1}s)\), with exponents \(s_{r(i)}\).
`ReorderingMap` is the space of actual intertwiners

\[
 I_{r^{-1}D}(r^{-1}\pi,r^{-1}s)\ \longrightarrow\ I_D(\pi,s).
\]

The normalized operator for \(r\) on the second list has a target indexed
by the twice-permuted data. `reorderingMap` composes it with `inducedCast`
using `permutedShape_undoSort`, `permutedBlocks_undoSort_heq` and
`permutedParameter_undoSort`. This fixes the identification of the target
without choosing a scalar. `IsReorderingValue` requires the map to arise
this way from an `IsNormalizedValue` for the given additive character and
self-dual Haar measure.

## Statement

`ReorderingNonzeroStatement` assumes irreducible admissible tempered
\(\pi_i\) over a p-adic field and weakly decreasing
\(\operatorname{Re}(s_{r(i)})\). It asserts existence and uniqueness of
the reordering value \(A\), its nonvanishing, and
\[
 N(w,\pi,s)\circ A\ne 0
\]
for every permutation \(w\) with a normalized value at \((\pi,s)\).
The generality comes from the normalized cocycle and tempered holomorphy
on the closed chamber. Every inversion of \(wr\) on the sorted list has
nonnegative real parameter difference, even when exponents coincide.

In §3.3 take \(r\) from \(w_2\) and \(w\) the reversal within each row
from \(w_1\). Whenever the latter operator factors as \(j q\) through
its image, nonvanishing of \(j q A\) implies nonvanishing of \(q A\).
Surjectivity onto an irreducible target and its identification as the
Langlands quotient are separate from the operator assertion in this file.
