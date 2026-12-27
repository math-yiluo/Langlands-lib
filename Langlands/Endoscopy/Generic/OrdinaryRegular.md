# Regularity of ordinary endoscopic rows

`OrdinaryRegularStatement` is a geometric prerequisite for the transfer
calculation in AGIKMS, *Local Intertwining Relations and Co-tempered
A-packets of Classical Groups*, Appendix D.3. It isolates the consequences
of the root and diagram hypotheses in the ordinary Lie algebra comparison.

Take a nonarchimedean local field \(F\) of characteristic zero and an
algebraic closure \(K\), both in `Type`. Let \(G,S,H\) be affine group
schemes locally of finite type over \(F\), with an `OrdinaryContext` \(C\)
and ordinary kernel data \(D\). Assume `OrdinaryGeometry C D` and
`C.CarriesRoots`. In particular the cocharacter isomorphism identifies
each coroot of \(H\) with a coroot of \(S\) whose corresponding root
pulls back to the original root on \(H\).

* If \(x\) is an image of \(y\), then \(x\) is regular in the Lie algebra
  of \(G\) and \(y\) is regular in that of \(H\).
* Every rational element stably conjugate over \(K\) to an element of
  `D.rows` is itself in `D.rows` and is regular. This includes rows for
  which no rational image exists.
* `OrdinaryFinite K D` is equivalent to the existence of finite rational
  orbit transversals for the image fibre of each row and for the reverse
  image fibre of each regular \(x\).

Here regularity is `LieKernel.Regular`, requiring nonzero Lie discriminant
and a maximal torus representing the element centralizer. The equivalence
leaves both image fibre conditions to be verified.
