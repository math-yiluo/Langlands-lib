# Galois invariance of the geometric character relation: statement

This file states the proposition
`TorusMoyPrasadCharacterRelationGaloisStatement` and does not prove it.

## Setting

Let \(F\) be a nonarchimedean local field of either characteristic
(`IsNonarchimedeanLocalField F`), \(\Omega\) the fixed separable closure
`SeparableClosure F`, \(K\subseteq\Omega\) the maximal unramified extension
`inertiaFixedField F` and \(O\) its valuation ring `fixedFieldIntegers F`.
Let \(S\) be a commutative group scheme over \(\operatorname{Spec}F\)
(`CommGroupScheme (Spec (CommRingCat.of F))`) whose structure morphism is
affine (`IsAffineHom S.toGrp.X.hom`), and \(T=S_K\) its base change
`torusUnramifiedBaseChange F S` along \(\operatorname{Spec}K\to
\operatorname{Spec}F\). No further hypothesis is made on \(S\): it need
not be a torus, and no splitting or tameness condition is imposed.

The relation `TorusMoyPrasadCharacterRelation F T s g X` of the module
`GeometricTorusDifference`, for a depth \(s\ge 0\), a point
\(g\in T(K)\) (`rationalPoints T.toGrp`) and a tangent vector
\(X\in\operatorname{Lie}(T)\) (`GenericLie O T.toGrp`, the kernel of
\(T(K[\varepsilon])\to T(K)\)), states that for every character \(\chi\)
of \(T_\Omega\)
\[
\nu\bigl(\chi(g)-1-d\chi(X)\bigr)\ \ge\ s,
\]
where \(\nu\) is the valuation `algebraicExtensionAddValuation F Ω` on
\(\Omega\), normalized so that a uniformizer of \(F\) has value \(1\),
\(\chi(g)\) is the value of \(\chi\) at the extension of \(g\) to an
\(\Omega\)-point and \(d\chi(X)\) is the coefficient of \(\varepsilon\) of
the value of \(\chi\) at the extension of \(X\) to a tangent vector of
\(T_\Omega\).

## The statement

For every \(\sigma\in\operatorname{Gal}(K/F)\) (`K ≃ₐ[F] K`), every depth
\(s\), every \(g\in T(K)\) and every \(X\in\operatorname{Lie}(T)\): if
`TorusMoyPrasadCharacterRelation F T s g X` holds, then
`TorusMoyPrasadCharacterRelation F T s (σ g) (σ X)` holds, where

- \(\sigma g\) is `rationalConjugate F K S.toGrp σ g`, the action of
  \(\sigma\) on \(T(K)=S(K)\) through the coefficients;
- \(\sigma X\) is
  `(GenericLie.equiv O T.toGrp).symm (Lie.baseChangeGaloisEquiv F K S.toGrp σ (GenericLie.equiv O T.toGrp X))`:
  the \(\sigma\)-semilinear action `Lie.baseChangeGaloisEquiv` of
  \(\sigma\) on the Lie kernel of \(T=S_K\) over \(K\). It identifies that
  kernel with the kernel of \(S(K[\varepsilon])\to S(K)\)
  (`Lie.kernelBaseChangeLinearEquiv`) and applies \(\sigma\) to the
  coefficients \(K[\varepsilon]\) (`Lie.kernelCoefficientEquiv`); it is
  read on the type synonym `GenericLie O T.toGrp` through the identity
  equivalence `GenericLie.equiv`.

The depth \(s\) is the same in hypothesis and conclusion.

The `haveI` clause of the proposition supplies the affineness of the
structure morphism of \(T\), as the base change of an affine morphism,
which `TorusMoyPrasadCharacterRelation` requires; it is a proof, not a
further hypothesis. The proposition quantifies over local fields \(F\) in
one universe `u`.

## Origin

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), construct in
Proposition B.6.9 (printed pp. 673–675) an isomorphism between the
Moy–Prasad quotients of the points of an induced torus and of its Lie
algebra, and assert in its proof that it is equivariant for the Galois
group "by functoriality" (printed p. 674). The proof of Theorem 13.5.1
(printed p. 476) uses that the isomorphism over \(K=k^{\mathrm{ur}}\) is
\(\operatorname{Gal}(K/k)\)-equivariant in order to descend it to \(k\).
In the Library the isomorphism over \(K\) on induced tori is described
through `TorusMoyPrasadCharacterRelation` (module
`GeometricTorusDifference`): for an induced Weil presentation the
comparison element of a point of depth \(r>0\) satisfies the relation with
that point at every depth \(s\le 2r\)
(`minimalCongruentWeilDifference_characterRelation`), and two tangent
vectors satisfying it with the same point at depth \(s>0\) differ by an
element of the depth-\(s\) Lie lattice
(`sub_mem_minimalCongruentLie_of_characterRelation`). The proposition
stated here is the Galois invariance of the relation, the input for the
\(\operatorname{Gal}(K/F)\)-equivariance of the isomorphism so described.
Kaletha–Prasad do not state this proposition; its formulation through the
character relation, for an arbitrary commutative group scheme with affine
structure morphism, is internal to the Library and derived from that use.

Source: `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`,
Proposition B.6.9 and its proof (printed pp. 673–675) and the proof of
Theorem 13.5.1 (printed p. 476).
