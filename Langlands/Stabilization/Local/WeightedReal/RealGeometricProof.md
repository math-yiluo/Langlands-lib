# Proof of the cutoff extension of real geometric distributions

`realGeometricExtension` proves `RealGeometricExtensionStatement` of
`Langlands.Stabilization.Local.WeightedReal.RealGeometric`. It carries out
the support argument of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1 (2016), V.1.3, p. 474, on the unweighted
invariant quotient built from the real source orbital forms `realSourceForm`.

Notation. \(X=G(\mathbb R)\), \(H\) is the smooth height `realHeight χ a`
with values in \(W=\mathbb R^n\), \(A\) is `realArchOrbital V D h` with
quotient map \(A.\mathrm{proj}\) from compact tests onto the orbital quotient
\(I\), and \(N\) is `almostCompactKernel` with quotient map
\([\cdot]_{ac}\) onto \(I_{ac}\) = `realIac V D h χ a`. The inclusion of
compact tests into almost compact tests is \(j\) = `includeCompactTest`,
and \(T_bf=(b\circ H)f\) is the cutoff coordinate `cutoffFamily V W H f b`.
The proof introduces no measure normalization beyond those already in
\(I\) and \(I_{ac}\).

## A cutoff for each geometric distribution

`exists_geometric_cutoff` shows that every \(\delta\) in `realGeom` has a
supporting set \(S\) and a compact smooth height test \(b\) equal to one
near \(H(x)\) for every \(x\in S\). By the definition of
`ArchOrbital.geometric`, \(\delta\) is supported on
\(S=\bigcup_{y\in s}\{x^{-1}y\,\alpha(x)\}\) for a finite set \(s\) of
representatives. The image \(H(s)\) is finite, hence compact; Mathlib's
`exists_compact_superset` encloses it in the interior of a compact set
\(L\), and `exists_height_cutoff_on` gives \(b\) with \(b=1\) on \(L\).
By `realHeight_conj` the height is constant on twisted conjugacy classes,
so \(H(S)=H(s)\), and the interior of \(L\) is a neighborhood of each
\(H(x)\), \(x\in S\), on which \(b=1\).

## Continuity of the cutoff formula

For a fixed \(\delta\) and any height test \(b\), the proof defines the
functional \(\mathrm{cut}(\delta,b)\) on \(I_{ac}\) as \(\delta\) composed
with evaluation at \(b\) of `quotientCutoffs`, that is
\([f]_{ac}\mapsto\delta(A.\mathrm{proj}(T_bf))\). It is linear because
`quotientCutoffs` is. It is continuous because \(I_{ac}\) carries the
quotient topology: its pullback along the quotient map is the composite of
the coordinate \(f\mapsto T_bf\), continuous for the topology
`almostCompactTopology` induced by `cutoffFamily`, with the continuous
maps \(A.\mathrm{proj}\) and \(\delta\).

## The cutoff computation on compact tests

Suppose \(\delta\) is supported on \(S\) and \(b\) is one near \(H(x)\)
for every \(x\in S\). For a compact test \(f\),
\[
  \mathrm{cut}(\delta,b)([jf]_{ac})=\delta\bigl(A.\mathrm{proj}(f)\bigr).
\]
Indeed, the difference of the two sides is
\(\delta(A.\mathrm{proj}((b\circ H)f-f))\). For \(x\in S\), continuity of
\(H\) makes \(b\circ H=1\) on a neighborhood of \(x\), so
\((b\circ H)f-f\) vanishes near \(x\) and \(x\) is outside its closed
support. The closed support is therefore disjoint from \(S\), and the
support condition on \(\delta\) kills the difference.

## Uniqueness of continuous extensions

Two continuous linear functionals \(u,v\) on \(I_{ac}\) that agree on
every class \([jf]_{ac}\) of a compact test are equal. Their pullbacks
along the quotient map are continuous and agree on the image of \(j\),
which is dense by `denseRange_includeCompactTest`; since \(\mathbb C\) is
Hausdorff the pullbacks are equal, and the quotient map is surjective.

## Linearity and the statement

Choosing a cutoff \(b_\delta\) and a supporting set for each \(\delta\) by
`exists_geometric_cutoff` defines \(T(\delta)=\mathrm{cut}(\delta,b_\delta)\).
The choice of \(b_\delta\) varies with \(\delta\), so additivity and
homogeneity are not immediate. They follow from uniqueness: by the cutoff
computation, \(T(\delta+\varepsilon)\) and \(T(\delta)+T(\varepsilon)\)
both send \([jf]_{ac}\) to \((\delta+\varepsilon)(A.\mathrm{proj}(f))\),
and likewise \(T(c\delta)\) and \(c\,T(\delta)\). This gives the complex
linear map \(T\) and the first clause of the statement.

For the second clause, let \(\delta\) be supported on any \(R\) and let
\(c\) be any height test equal to one near \(H(R)\). By the cutoff
computation \(T(\delta)\) and \(\mathrm{cut}(\delta,c)\) agree on compact
tests, hence are equal, and \(\mathrm{cut}(\delta,c)([f]_{ac})\) is
\(\delta(A.\mathrm{proj}(T_cf))\) by definition. Finally, any linear map
satisfying the first clause agrees with \(T\) on compact tests at every
\(\delta\), so it equals \(T\); this is the uniqueness in the statement.
