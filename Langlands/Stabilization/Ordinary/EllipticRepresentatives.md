# Kottwitz representatives of the Galois elliptic index set

`Setting.ellipticOutsideEquiv` identifies two descriptions of the elliptic
index set for the absolute Galois groups. On one side are Kottwitz data
modulo `EllipticDatum.IsIso`, subject to the global relevance and
unramifiedness conditions on their images. On the other are the classes
`S.galoisForm.EellOutside V`. This compares Kottwitz, *Stable trace formula:
cuspidal tempered terms* (1984), §§7.1–7.3, with the ordinary case of
Kottwitz–Shelstad, *Foundations of twisted endoscopy* (1999), (2.1.4a),
using the indexing conditions from Arthur, *A stable trace formula I*,
§4, pp. 57–58.

## Recovering a representative

Take an elliptic global datum `D` over `S.galoisForm`. Its actual conjugation
cocycle $c$ represents the trivial class locally. If the local coboundary
is given by $z$, then for each matrix lift $x$ of $d(\sigma)$ we have

$$
c(d(\sigma)) = z x z^{-1} x^{-1},
\qquad z^{-1}c(d(\sigma))x=xz^{-1}.
$$

`IsLocallyTrivialAt.of_cohomologous` uses the second equality to give the
central correction for the geometric closure map. The standard embedding
of algebraic closures gives a conjugate decomposition map. Applying
`IsLocallyTrivialAt.conjugate` with the inverse conjugator gives the
correction at that embedding. `toElliptic` uses this at every finite and
real place, retaining the subgroup, the semisimple element and the cocycle.

The equality `fromEllipticGalois_toElliptic` follows from `D.cocycle_eq`
and proof irrelevance. In the other direction a Kottwitz datum can have a
different representative of its twisting class. The two resulting data are
isomorphic by `toElliptic_fromEllipticGalois`.

## Passing to classes

`ellipticSetoid_iff` and `ellipticClass_eq_iff` express the equivalence
relation as existence of an isomorphism of elliptic data.
For any predicate `P` on Galois data implying ellipticity,
`ellipticClassesEquiv` descends the maps in both directions to the classes
of representatives satisfying `P`. The specialization to relevant data
unramified outside $V$ gives `ellipticOutsideEquiv`.

Composing with `ofGaloisEellOutside` gives `ellipticOutsideEmbedding`
into the classes of the given Weil setting. Its image is exactly the
image of the Galois classes, as proved by `range_ellipticOutsideEmbedding`.
This leaves open the existence of Galois representatives of arbitrary
Weil classes.
