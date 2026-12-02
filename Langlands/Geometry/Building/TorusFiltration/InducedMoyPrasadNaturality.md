# Proof of the induced Moy–Prasad naturality statement

The module `Langlands.Geometry.Building.TorusFiltration.InducedMoyPrasadNaturality`
proves `InducedMoyPrasadNaturalityStatement` (module
`InducedMoyPrasadNaturalityStatement`) by the theorem
`inducedMoyPrasadNaturality`.

## Notation

Let \(F\) be a nonarchimedean local field, \(\Omega\) = `SeparableClosure F`,
\(K\) = `inertiaFixedField F` and \(O\) = `fixedFieldIntegers F`. For an
induced torus \(T\) over \(K\) (`hT : IsInducedTorus T`) and
\(0<r\le s\le 2r\), write \(T(K)_r\) = `minimalCongruentPoints F T hT.isTorus r`,
\(\mathfrak t(K)_r\) = `minimalCongruentLie F T hT.isTorus r`, and
\(\Phi_T\) = `minimalCongruentMoyPrasadOfInduced F T hT r s hr hrs hs` for the
comparison
\(T(K)_r/T(K)_s\cong\mathfrak t(K)_r/\mathfrak t(K)_s\) of the chosen Weil
presentation (module `InducedMoyPrasadTransport`). For a presentation
\(P\) (`InducedWeilPresentation F T`), \(\Phi_P\) =
`minimalCongruentMoyPrasadOfWeilIso F T hT P.E P.iso r s hr hrs hs`.

The tool is the relation `TorusMoyPrasadCharacterRelation F T s g X` of the
module `GeometricTorusDifference`: for every character \(\chi\) of
\(T_\Omega\), \(\nu(\chi(g)-1-d\chi(X))\ge s\), where \(\nu\) is the additive
valuation of \(\Omega\) normalized on \(F\). That module proves that the
relation is preserved by homomorphisms (`TorusMoyPrasadCharacterRelation.map`),
that on the Weil torus \(W=\operatorname{Res}_{(\prod_i E_i)/K}\mathbf G_m\)
the coefficient difference `minimalCongruentWeilDifference` of a point of
depth \(r\) satisfies it at depth \(s\)
(`minimalCongruentWeilDifference_characterRelation`), and that on \(W\) two
tangent vectors in the relation with the same point differ by an element of
the depth-\(s\) Lie lattice
(`sub_mem_minimalCongruentLie_of_characterRelation`).

## Representatives

`minimalCongruentMoyPrasadOfWeilIso_characterRepresentative`: let
\(e:T\cong W\) be an isomorphism onto a Weil torus and \(g\in T(K)_r\). Put
\(p=e(g)\in W(K)_r\), \(Y\) its coefficient difference and
\(X=d(e^{-1})(Y)\in\mathfrak t(K)_r\) (`map_minimalCongruentLie_le`). Then the
comparison of the presentation \(e\) sends the class of \(g\) to the class of
\(X\), and the relation holds for \((g,X)\) at depth \(s\). The first claim
unfolds the comparison as the transport of
`InducedTorusShallow.minimalCongruentMoyPrasadOfWeil` along the point
quotient map of \(e\) and the Lie quotient equivalence of \(e^{-1}\)
(`minimalCongruentLieQuotientEquiv F hW.isTorus hT.isTorus e.symm r s`), and
applies `minimalCongruentMoyPrasadOfWeil_mk` to \(p\). The second claim maps
the relation for \((p,Y)\) by \(e^{-1}\) and uses
\(e^{-1}(e(g))=g\) (`comp_groupHom_comp`, `e.hom_inv_id`).

`minimalCongruentMoyPrasadOfInduced_characterRepresentative` is the same
statement for \(\Phi_T\): by definition \(\Phi_T=\Phi_P\) for the presentation
\(P\) chosen from `nonemptyInducedWeilPresentation`, so the previous lemma
applies with \(e=\) `P.iso`. The Weil torus is induced by
`IsInducedTorus.of_iso` (private lemma `isInducedTorus_of_iso_into`).

## Uniqueness

`sub_mem_minimalCongruentLie_of_induced_characterRelation`: for \(0<s\), a
\(K\)-point \(g\) of \(T\) and tangent vectors \(X,Y\) in the relation with
\(g\) at depth \(s\), \(X-Y\in\mathfrak t(K)_s\). Proof: transport both
relations to the chosen Weil torus by \(e=\) `P.iso`, apply
`sub_mem_minimalCongruentLie_of_characterRelation` there, and carry
\(de(X)-de(Y)=de(X-Y)\) back by \(d(e^{-1})\), using
\(d(e^{-1})\circ de=d(e^{-1}\circ e)=\mathrm{id}\) (`GenericLie.map_comp`,
`GenericLie.map_id`) and `map_minimalCongruentLie_le`. The private lemma
`lieQuotient_mk_eq_of_characterRelation` restates this as equality of the
classes of \(X\) and \(Y\) in \(\mathfrak t(K)_r/\mathfrak t(K)_s\).

## The two clauses

`minimalCongruentMoyPrasadOfPresentation_eq` proves presentation
independence, \(\Phi_P=\Phi_T\). Both are multiplicative equivalences, so it
suffices to compare them on the class of each \(g\in T(K)_r\). Both send it
to the class of a representative in the relation with \(g\) at depth
\(s\), and these classes agree by uniqueness, with \(s>0\) from
\(0<r\le s\).

`minimalCongruentMoyPrasadOfInduced_natural` proves naturality for a
homomorphism \(f:T\to U\) of induced tori. For the class of
\(g\in T(K)_r\), let \(y=f(g)\in U(K)_r\), let \(X\) be a representative for
\(\Phi_T\) at \(g\) and \(Y\) one for \(\Phi_U\) at \(y\). The vector
\(Z=df(X)\) lies in the depth-\(r\) Lie lattice of \(U\)
(`map_minimalCongruentLie_le`) and is in the relation with \(y\) by
`TorusMoyPrasadCharacterRelation.map`. Uniqueness on \(U\) identifies the
classes of \(Y\) and \(Z\). The class of \(Z\) is the image of the class
of \(X\) under `minimalCongruentLieQuotientMap`, which is the claimed
equality.

`inducedMoyPrasadNaturality` introduces the data of the statement, supplies
the instances `IsAffine T.X.left` and `IsAffine U.X.left` from
`IsInducedTorus.isAffine` as the statement does, and applies the two
theorems.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Proposition
B.6.9 and its proof, printed pp. 673–674 (PDF pp. 704–705). For an induced
torus the source checks independence of the product presentation and
functoriality by identifying the isomorphism with the restriction of the
isomorphism of the split torus over a splitting field. The Lean proof
uses the same reduction to a splitting field in the form of the character
relation over \(\Omega\): on a split torus the comparison is
\(1+x\mapsto x\) in each coordinate, and the relation states that every
character sends the point and the tangent vector to values that agree to
first order up to depth \(s\).
