# Integral orbits and uniqueness of sections

`SpringerDatum.CriterionStatement` combines two properties of the section
description of the affine Springer fibre in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §3.2. It allows an arbitrary scheme with a
group action in place of the adjoint representation.

* `LoopCriterionStatement` tests the class of a loop \(g\) in the
  Grassmannian for membership in the fibre. For a flat group locally of
  finite presentation, this is equivalent to `IntegralOrbit`, the existence
  of a disc point restricting to \(g^{-1}\cdot\gamma\) on the puncture.
  The inverse comes from using a left torsor with frame \(g\).
* `SectionUniquenessStatement` says that for a separated target each
  framed torsor has at most one section with prescribed frame value.
  This applies even if the underlying torsor has no global trivialization.

Both statements apply over arbitrary coefficient algebras. The first tests
classes in the image of the coset map and makes no surjectivity assertion.
