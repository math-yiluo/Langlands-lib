# Picard rank equality on the geometric fibre: proof

This module proves `CurvePicardGeometricEqualityStatement` as
`curvePicardGeometricEquality`. The implication
`curvePicardGeometricEquality_of_curvePicardTorsionBound` derives it from
`CurvePicardTorsionBoundStatement`, and `curvePicardGeometricEquality` applies it
to the proof `curvePicardTorsionBound`. The argument applies the sharp Picard
torsion bound to the algebraic-closure fibre and compares the two genera and the
torsion rank with the original curve.

## Geometric genus after extension to the algebraic closure

`curveGeometricGenus_baseChange_eq_reduction` states that, for a proper and
geometrically reduced scheme \(p : Y \to \operatorname{Spec} k\), the geometric
genus of the base change \(Y_{\bar k} \to \operatorname{Spec} \bar k\) equals the
geometric genus of the reduction of \(Y\) over \(k\). Here \(\bar k\) is
`AlgebraicClosure k`.

Geometric reducedness makes \(Y\) reduced, so the closed immersion of the
reduction is an isomorphism and the composite to \(\operatorname{Spec} k\) is
again geometrically reduced. Both base changes to \(\bar k\) are proper and of
finite type over a field, hence noetherian. The algebraically closed case
`curveGeometricGenus_eq_normalization_of_isAlgClosed` computes the geometric
genus of \(Y_{\bar k}\) as the arithmetic genus of `smoothLocusNormalization`:
the relative normalization of the whole fibre \(Y_{\bar k}\) in its smooth
locus, which comes with its map `fromSmoothLocusNormalization` to
\(Y_{\bar k}\). This is not the normalization of the smooth open subscheme
itself. The geometrically reduced case
`curveGeometricGenus_eq_normalization_of_geometricallyReduced` gives the same
description of the reduction's geometric genus: it is the arithmetic genus of
the relative normalization of the base change of the reduction in its own smooth
locus over \(\bar k\). The base changes of \(Y\) and of its reduction are
isomorphic over \(\bar k\), and `exists_smoothLocusNormalizationIso_of_iso_square`
shows that this isomorphism of the two fibres induces an isomorphism of their
relative normalizations in their respective smooth loci, compatible with the maps
to the fibres and hence with the maps to \(\operatorname{Spec}\bar k\).
`arithmeticGenus_eq_of_iso_over_field` then identifies the arithmetic genera of
these relative normalizations.

## The equality criterion

`curvePicardGeometricEquality_of_curvePicardTorsionBound` proves the
proposition. Let \(Z\) be the reduction of \(Y\), let \(\ell\) be a prime
invertible in \(k\), and suppose that
\(p_a(Z) + g(Z) \le \dim_{\mathbb F_\ell} \operatorname{Pic}(Z)[\ell]\).
Write \(P = Y_{\bar k}\) with projection \(q : P \to \operatorname{Spec}\bar k\).

1. Base change of a field extension preserves the topological Krull dimension,
   so \(P\) has dimension one. Geometric reducedness and geometric connectedness
   make \(P\) reduced and connected, and \(\ell\) stays invertible in \(\bar k\).
2. `CurvePicardTorsionBoundStatement` for \(q\) gives finiteness of
   \(\operatorname{Pic}(P)[\ell]\), the upper bound
   \(\dim \operatorname{Pic}(P)[\ell] \le p_a(P) + g(P)\), and the equality
   criterion over an algebraically closed field.
3. Flat base change of cohomology, `Scheme.arithmeticGenus_pullback`, gives
   \(p_a(P) = p_a(Y)\). Since the reduction map is an isomorphism, a pullback of
   the structure sheaf along it gives \(p_a(Y) = p_a(Z)\). The geometric genus
   comparison above gives \(g(P) = g(Z)\).
4. Pullback of line bundles along \(P \to Y\) is injective on Picard groups by
   `Langlands.AlgebraicGeometry.Picard.injective_pic_map_fieldExtension_of_isProper`.
   Composing with the inverse of the reduction isomorphism gives an injective
   homomorphism \(\operatorname{Pic}(Z) \to \operatorname{Pic}(P)\). Its restriction
   to \(\ell\)-torsion is an injective \(\mathbb F_\ell\)-linear map into a
   finite-dimensional space, so
   \(\dim \operatorname{Pic}(Z)[\ell] \le \dim \operatorname{Pic}(P)[\ell]\).
5. Combining these, \(p_a(P) + g(P) \le \dim\operatorname{Pic}(P)[\ell]\). With the
   upper bound of step 2 this is an equality, and the criterion of step 2 shows
   that every point of \(P\) is smooth or multicross.

The argument follows the Stacks Project, *Algebraic Curves*, version `ed88ff78`,
literature ID `stacks-project-ed88ff78-algebraic-curves`, SHA-256
`c4e3d4c0fc533a3d46ce07c1bd6ec49f03e02c131da30ed275ada4bc9f82c030`,
Proposition 17.3 (tag 0C20, pp. 37–38) and Lemmas 18.1 and 18.6 (tags 0CE1 and
0CE6, pp. 38–40). The Stacks Project, *Semistable Reduction*, version `ed88ff78`,
literature ID `stacks-project-ed88ff78-semistable-reduction`, SHA-256
`4e0302b02650015a5dae9fb1abb49656feb41326a66294098daecc736ea87b0c`, applies the
criterion on the geometric special fibre in Sections 16 and 17 (tags 0CEG and
0CEI, pp. 55–58).
