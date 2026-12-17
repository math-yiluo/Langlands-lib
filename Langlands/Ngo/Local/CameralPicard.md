# Local Picard comparison and the dimension formula

`CameralPicardStatement` collects the geometric disc results of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §§3.7.3–3.8,
printed pp. 47–49. This file states the result and deduces its
specialization to the cameral root functor of §2.4.

Let \(K\) be algebraically closed and \(P\) a reduced root datum with a
base in good characteristic. Both lattices are finite free. Write \(X\)
for the character lattice and \(W\) for the Weyl group. Consider any arc
from the disc to the toral quotient along which the discriminant is
nonzero. Let \(G\) be a smooth affine commutative group on the disc.
Write \(R=K[[t]]\), \(F=K((t))\), \(B\) for the cameral
algebra on the disc and \(\widetilde B\) for its normalization in the
generic fibre. Assume a comparison on affine tests from \(G\) to the
fixed Weil group for \(B\), invertible on \(F\)-algebras, injective on
all tests and lifting dual-number points over the identity.

`CameralPicardStatement.of_root` applies this to \(G=J_a\) for a smooth
affine commutative group \(J\) on the quotient representing the cameral
root functor. Smoothness and affineness pull back. The comparison forgetting
the root conditions satisfies the two required comparisons by
`isIso_arcRootComparison` and `tangentComparison_arcRoot`.

`CameralPicardResult` packages the conclusions.

* `HasNormalizedPicard` supplies the normalized group
  \(H\) representing the fixed Weil functor for \(\widetilde B\).
  With its generic identification it is the finite type Néron model.
  The integral points inject with image the greatest algebraically bounded
  subgroup. The valuation on rational points has that kernel and maps
  onto a finite rank free abelian group.
* The change of group on framed torsors induces a continuous map on
  geometric points, surjective over algebraically closed extensions.
  Its kernel is represented by an affine group of finite type, with
  dimension the colength of the map of Lie modules. For presentations
  by finite type stages, the normalized Picard group has dimension zero
  and its \(K\)-points identify topologically and as a group with the
  discrete valuation lattice. Presentations by finite type stages exist
  for both groups.
* Put \(\mathfrak t=(K\otimes_{\mathbb Z}X)^\vee\). The invariant space
  \[
  ((\widetilde B/\operatorname{im} B)\otimes_K\mathfrak t)^W
  \]
  has finite dimension \(\delta=\texttt{lieDefectDimension}(a)\).
  Every ind-scheme presentation of the framed torsor functor of \(G\)
  has dimension \(\delta\), with the natural casts to the dimension
  type `WithBot ℕ∞`. For any smooth affine commutative representative of
  the normalized functor, the Lie colength is \(\delta\) and the split
  rank of its special fibre plus the conductor equals the rank of \(X\).
* Geometric generic lifts exist. Each gives a free orbit and a monodromy
  map \(\pi\) factoring uniquely through tame inertia. Write \(c\) for
  the codimension in \(\mathfrak t\) of the fixed space of its image.
  Then
  \[
    2\delta+c=\operatorname{ord}_t(a(\mathrm{disc})).
  \]
  For any primitive root of unity of order \(|W|\), there is an inertia
  element acting by that scalar on the corresponding root of the
  parameter. The image of every such element generates the image of
  inertia and gives the same conductor by its fixed space.
