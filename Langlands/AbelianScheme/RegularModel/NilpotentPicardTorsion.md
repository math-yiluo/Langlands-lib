# Picard torsion in a nilpotent thickening

`pic_eq_one_of_nilpotent_pullback` concerns a quasi-compact separated scheme
\(X\) and a nilpotent closed immersion \(i : Y \to X\) with \(Y\) quasi-compact.
Let \(h \neq 0\) be invertible on \(X\), and let \(L\) be a Picard class with
\(L^h = 1\) whose pullback to \(Y\) is trivial. The lemma shows \(L = 1\) under
either of two hypotheses:

1. some integer \(p\) prime to \(h\) vanishes in the global functions of \(Y\);
2. every global unit of \(Y\) lifts to a global unit of \(X\).

The proof represents \(L\) by a unit cocycle \(z\) on a finite affine cover, via
the finite unit presentation of a line-bundle representative. It compares
Picard classes with first cohomology of the unit sheaf through
`Group.unitCohomologyAddEquiv`. The pullback of \(z\) to \(Y\) is a
coboundary \(\delta b\). On each affine open of the cover the restriction of
units is surjective, so \(b\) lifts to a unit cochain \(a\) on \(X\). The cocycle
\(z' = z - \delta a\) represents the same class and is congruent to one on all
pairwise intersections, which are affine because \(X\) is separated.

- Under the first hypothesis, `unit_pow_primePow_eq_one` gives \(p^n z' = 0\) for
  some \(n\). The class is killed by \(h\) and by \(p^n\), which are coprime, so
  it is trivial.
- Under the second hypothesis, the class of \(h z'\) is trivial, so
  \(h z' = \delta a'\) for a unit Čech 0-cochain \(a'\). Since \(z'\) reduces
  to zero, the reduction of \(a'\) to \(Y\) has zero coboundary. Its local
  units therefore glue to a global unit \(v\) of \(Y\)
  (`exists_globalCochain_eq`). Let \(w\) be a global unit of \(X\) lifting
  \(v\), and let \(b'\) be \(a'\) minus the 0-cochain of restrictions of \(w\)
  (`globalCochain`). This 0-cochain has zero coboundary
  (`d_globalCochain`), so \(\delta b' = h z'\), and \(b'\) reduces to the
  identity on \(Y\). Unique \(h\)-division of units congruent to one
  (`existsUnique_unitPowLift`) on each affine open gives a 0-cochain \(c\)
  with \(h c = b'\) and \(c\) congruent to one. Then \(\delta c - z'\) is
  congruent to one on each pairwise intersection and is killed by \(h\). The
  same uniqueness, applied on those affine intersections, gives
  \(\delta c = z'\). So \(z'\) is a coboundary and the class is trivial.
