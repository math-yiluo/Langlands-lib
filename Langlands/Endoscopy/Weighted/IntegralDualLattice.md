# Recognizing a full lattice by integral coordinates

`HasLatticeBasis L` means that the additive subgroup \(L\) of a real
normed space \(E\), viewed as an integer submodule, is the integer span
of a finite real basis of \(E\).

For applications to projected heights, let \(p:Y\to E\) be additive,
with \(Y\) a finitely generated abelian group. `HasLatticeBasis.of_range`
shows that its image is a full lattice if

* the image spans \(E\) over \(\mathbb R\), and
* every integer functional on \(Y\) vanishing on the kernel of \(p\)
  is the composite of \(p\) with a real linear functional, after casting
  the values to \(\mathbb R\).

This criterion follows from elementary duality. Pulling the integer
functionals of the image back to \(Y\) gives the extension property
of `of_extensions`. Choose an integer basis of the image, which is
finitely generated and torsion free. Apply the real extensions of its
coordinate functionals to a real linear relation among the basis vectors.
Each coefficient vanishes. The vectors span \(E\) by hypothesis, so they
give the required real basis.

Mathlib's integer span construction then gives discreteness and
countability. For Borel Haar measure in finite dimension, the half-open
parallelepiped of this basis is an additive fundamental domain with
nonzero real measure, by the covolume formula. This applies also to a
zero-dimensional face.
