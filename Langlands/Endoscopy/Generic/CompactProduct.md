# Compact normalization and product classes

`CompactProductStatement` gives two results about Haar measures and
regular Lie orbits. They supply a measure calculation for the comparison
with a product of two proper factors in AGIKMS, *Local Intertwining
Relations and Co-tempered A-packets of Classical Groups*, Appendix D.3.

First let \(L,R,H\) be locally compact second countable topological groups
with Borel measurable structures. Suppose each has a compact open subgroup
containing every compact subgroup. Give this subgroup volume one in each
group. Every topological group isomorphism \(e:L\times R\to H\) then satisfies
\[
  e_*(dl\otimes dr)=dh.
\]

For the second result work over a nonarchimedean local field \(F\) with
an extension \(K\). Take affine group schemes \(H,L,R\) locally of finite
type, with Lie kernels for a common additive character. Assume the following
product coordinates as in `ClassCoordinatesStatement`.

* The rational point groups are identified by a topological group
  isomorphism carrying the product of the two ambient Haar measures to
  the given ambient measure on \(H\).
* A continuous linear equivalence of rational Lie algebras respects brackets
  and intertwines the rational adjoint actions.
* There are group and linear product identifications over \(K\) respecting
  the adjoint actions, with the linear identification compatible with
  extension of rational Lie elements.

For each of the three kernels suppose every regular Lie stabilizer has the
largest compact open subgroup above and its prescribed measure is the
corresponding normalized Haar measure. Fix \(y\) such that every rational
point in its \(K\)-orbit and both coordinates of each such point are regular.
Then `ClassProduct` holds at \(y\). In particular the rational and geometric
orbit tests split and the compatible quotient measures correspond under a
measurable equivalence respecting the orbit maps.
