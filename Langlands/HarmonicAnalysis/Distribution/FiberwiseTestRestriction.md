# Restricting a test function near a fiber

Given a map \(p:X\to Y\), an open subset \(U\) of \(X\), and a
Schwartz–Bruhat test \(f\) on \(X\), `testRestrictionDomain` consists
of the parameters whose fibers meet the nonzero set of \(f\) only in
\(U\). This domain is open if \(p\) is continuous and \(Y\) is Hausdorff.
The support of \(f\) is compact because \(f\) is a Schwartz–Bruhat test
and closed because \(f\) is locally constant. Its part outside \(U\) is
therefore compact and has closed image in \(Y\).

Suppose \(X\) is Hausdorff and \(Y\) is also locally compact and totally
disconnected. At any parameter in that domain, `exists_testRestrictionNear`
gives a clopen neighborhood \(W\) and a single test \(g\) on \(U\) whose
extension by zero agrees with \(f\) throughout \(p^{-1}(W)\). Choose
\(W\) inside the domain and apply `clopenCutoff` to
\(p^{-1}(W)\cap\operatorname{supp}(f)\). This clopen set is contained in
\(U\), and every point of \(p^{-1}(W)\) outside it has \(f\)-value zero.

The construction combines compactness of the nonzero set of a
Schwartz–Bruhat test with the usual existence of clopen neighborhoods
in locally profinite spaces. It applies to orbit integrals when \(p\) is
constant on the relevant orbits.
