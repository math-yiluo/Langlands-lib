# Finite orbit transversals in both directions of ordinary transfer

`OrdinaryFibresStatement` derives the finiteness needed to form ordinary
endoscopic orbital sums from the geometry of the diagrams. This is a
prerequisite for the comparison in AGIKMS, *Local Intertwining Relations
and Co-tempered A-packets of Classical Groups*, Appendix D.3.

Let \(F\) be a nonarchimedean local field of characteristic zero and \(K\)
an algebraic closure, both in `Type`. Let \(G,S,H\) be affine group schemes
locally of finite type over \(F\). Fix an ordinary context \(C\) and kernel
data \(D\) satisfying `OrdinaryGeometry C D`.

* For every rational Lie element \(y\) of \(H\), the set of its images in
the Lie algebra of \(G\) admits a finite transversal for rational conjugacy.
* For every rational Lie element \(x\) of \(G\), the set of all \(y\)
whose images include \(x\) also admits a finite transversal for rational
conjugacy in \(H\).
* If `C.CarriesRoots` holds, `OrdinaryFinite K D` follows, including the
stable class transversals for rows without rational images.

A transversal is a family indexed by some `Fin n` in the indicated fibre
meeting each rational orbit there exactly once. The assertions allow empty
fibres and do not require a reverse fibre to consist of one stable class.
