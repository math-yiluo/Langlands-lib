# Matrix representations of global components at the places

This module supplies the group-scheme inputs of
[`TranslateFinitenessProof.lean`](TranslateFinitenessProof.md), the proof of
[`TranslateFinitenessStatement`](TranslateFiniteness.md): a representation of a
global component whose kernel on rational points is the central torus, its
transport to the localized components at the places, and the semisimplicity of
the matrices of central points. The local constructions lie in the namespace
`Langlands.Stabilization.Geometric.TranslateFiniteness`.

## Scalar extension of representations

- `MatrixRepresentation.baseChange_restrict`: restricting a matrix representation along a
  homomorphism \(f\) and then extending scalars equals extending scalars and
  restricting along the base change of \(f\). Both sides unfold to the same
  composite.
- `rationalMatrix_baseChange_eq_one`: if \(\rho\) is trivial on all test points
  \(T\to G\), then its scalar extension is trivial on every rational point
  (`MatrixRepresentation.pointMatrix_baseChange`).
- `rationalExtend_eq_geometricRationalPoint`: for a field extension \(L/k\),
  the extension `GaloisPointComparison.rationalExtend k L G x` of a rational
  point \(x\) is the constant point `geometricRationalPoint G.X x`. Both are
  maps into a pullback, compared by `pullback.hom_ext`.
- `RealCompactForm.rationalMatrix_baseChange_extend`: the scalar extension of \(\rho\),
  evaluated on the extension of \(x\), is \(\rho(x)\) with the field map applied
  entrywise. This is
  `MatrixRepresentation.rationalMatrix_baseChange_geometricRationalPoint` after
  the previous identification.

## Localized components

Let \(l\) be a `ComponentLocalization C D`: an identification of the scalar
extension of a component \(C\) over \(F\) with a component \(D\) over an
extension \(K\).

- `localRep l ρ` is the representation of \(D\) obtained from a representation
  \(\rho\) of \(C\) by scalar extension to \(K\), composed with the inverse of the
  identification.
- `rationalPoints_map_inv_hom`: on rational points, the inverse identification
  undoes the identification.
- `localRep_onPoints`: on the localization `l.onPoints x` of a rational point
  \(x\) of \(C\), the matrix of `localRep l ρ` is \(\rho(x)\) with
  \(F\to K\) applied entrywise.
- `localRep_eq_one`: let \(e:Y\to C\) and \(e':Y'\to D\) be homomorphisms and
  \(\varphi\) an identification of the scalar extension of \(Y\) with \(Y'\)
  compatible with \(l\), that is \(e'\circ\varphi=l\circ e_K\), where \(e_K\) is
the scalar extension of \(e\) and \(l\) stands for its identification. If \(\rho\)
  restricted along \(e\) is trivial on all test points, then `localRep l ρ` is
  trivial on the image under \(e'\) of every rational point of \(Y'\). The
  compatibility rewrites the restriction of `localRep l ρ` along \(e'\) as the
  scalar extension of \(\rho\circ e\) restricted along \(\varphi^{-1}\).

## The central torus at the places

`GlobalCentralTorus.embedAt_rationalAt` in [RationalTorusFibreProof](RationalTorusFibreProof.md): for the common central torus \(Z\) of a global K-group, a
finite set \(V\) of places, a global component index \(i\) and a rational point
\(y\) of \(Z\), the local embedding `Z.embedAt V (G.indices V i)` of the
localization `Z.rationalAt V y` equals the localization
`G.rationalAt V i` of the image of \(y\) in the component \(i\). At each place
this follows from `GaloisPointComparison.rationalExtend_map` and the
compatibility `Z.localizes` of the local embeddings with the global one.

## A representation killing a central subgroup

`exists_rep_kernel`: let \(H\) be a connected reductive group over a field \(k\)
and \(z:Y\to H\) a closed central subgroup of multiplicative type. Some matrix
representation \(\sigma\) of \(H\) is trivial on all test points of \(Y\), and
every rational point of \(H\) with \(\sigma(x)=1\) comes from a rational point of
\(Y\). The proof takes the fppf quotient \(q:H\to H/Y\) of
`relativeCentralMultiplicativeTypeQuotient`. The quotient is locally of finite
type by descent along the faithfully flat \(q\)
(`locallyOfFiniteType_of_surjective_flat_locallyOfFinitePresentation_comp`), so
`affineLinearEmbeddingStatement` gives a closed embedding
\(\rho:H/Y\to GL_N\). Put \(\sigma=\rho\circ q\). The fibre description of the
quotient (`RelativeRoot.IsFppfQuotient.fibers_iff`) shows that \(q\) is trivial
on \(Y\), and that a rational point with \(q(x)=1\) lies in the image of \(Y\);
\(\rho\) is injective on rational points
(`MatrixRepresentation.rationalMatrix_injective`).

## Semisimplicity

`isGeometricallySemisimple_rationalMatrix`: for a group \(Y\) of multiplicative
type over \(k\), every matrix representation sends each rational point to a
matrix that is semisimple over an algebraic closure. The point, viewed over the
algebraic closure, has semisimple image by
`SemisimplePoints.isSemisimple_of_isMultiplicativeType`. Naturality of the
affine matrices (`MatrixRepresentation.affineMatrix_naturality`,
`JordanComponents.rationalMatrix_eq_affineMatrix`) identifies that image with
the rational matrix with the field embedding applied entrywise.
