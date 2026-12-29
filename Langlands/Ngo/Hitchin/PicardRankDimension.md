# The abelian dimension and the contribution of a frame

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.9.3,
pp. 69–70, gives the abelian dimension as the total dimension minus
the defect under the hypothesis of Lemma 4.8.4. The following derived
dimension calculation starts after the identification of affine rank
with defect. It keeps track of the additional dimension for a
trivialization as in §§4.5.6–4.5.7.

For a smooth affine commutative group \(J\) on \(X\), suppose the
unframed Picard group has affine rank \(\delta\) in the
sense of `HasPicardAffineRank`. Take any model \(P\) of the sheaf of
classes and a smooth commutative group \(F\) of dimension \(d\) over
the algebraically closed ground field. Suppose there is a smooth
affine homomorphism \(F\to P\) of relative dimension \(r\).
`PicardRankDimensionStatement` asserts that there is an \(a\) with
\[
   d=a+\delta+r,\qquad
   \operatorname{ranks}(P)=(a,\delta),\qquad
   \operatorname{ranks}(F)=(a,r+\delta).
\]
The ranks refer to the abelian quotient and the affine kernel on
the identity component, in that order. The statement characterizes
every possible pair of ranks on \(F\).

The identity of \(P\) gives \(r=0\). For a forgetful map on classes,
\(r\) is the dimension of its kernel. Global automorphisms can identify
different frames. Under `HasFramingProjection` the marking group maps
étale to this kernel, so both have dimension \(r\). At a regular mark
this gives the dimension of the marking torus, as in `regularFramingRank`.

Here \(d\) measures the presenting group \(F\). In the finite-stabilizer
setting of the Picard stack the corresponding unframed dimension is
\(d-r\). For a family with these presentations and constant \(d,r\)
on geometric fibres, the relation \(a+\delta=d-r\) supplies the
dimension identity for the semicontinuity argument in §§5.6.2–5.6.3.
Section 5.6.6 applies the stratification on the anisotropic open.
The statement is fibrewise and assumes the presentation and the
affine rank comparison.
