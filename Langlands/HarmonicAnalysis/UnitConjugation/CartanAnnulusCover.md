# Annulus representatives of regular points on compact sets

Let \(A\) be a noncommutative finite-dimensional semisimple algebra in
normed module coordinates over a characteristic-zero nonarchimedean
local field \(F\). Fix \(\pi\in F^\times\) with \(\|\pi\|<1\).
`CartanAnnulusCoverStatement` associates to each compact \(K\subset A\)
a compact set \(P\) disjoint from all central translates of nilpotents.
Every regular point of \(K\) is conjugate to \(sY+Z\) with \(Y\in P\),
\(Z\) central and \(s\in F^\times\) of norm at most one.

Use the finite regular Cartan classes to choose a Cartan for each regular
parameter and `exists_compact_cartanParameters` to constrain the
parameters that have conjugates in \(K\). The trace-form decomposition
along the center and its orthogonal complement projects each of these
compact parameter sets to a bounded set in the corresponding Cartan.
For a regular parameter the orthogonal part is nonzero, since a regular
central element has commutative centralizer equal to \(A\). A nonnegative
power of \(\pi\) writes this orthogonal part as a dilation from a compact
annulus. In a reduced Cartan containing the center, an element which
is a central translate of a nilpotent is itself central. Hence the annulus
in the center-orthogonal part is disjoint from those translates. The
finite union of these annuli gives \(P\).

The compact-annulus reduction implements the scaling step at the end of
Harish-Chandra, *Admissible invariant distributions on reductive p-adic
groups*, AMS, 1999, §7, printed p. 47, following the choice of a
contracting scalar on p. 42.
