# The minimal congruent Moy–Prasad comparison in an induced Weil presentation

Let \(F\) be a nonarchimedean local field, of either characteristic, \(K\) the
maximal unramified extension of \(F\) inside its separable closure, and \(O\)
the valuation ring of \(K\). Let \(E_i\) (\(i\in I\), \(I\) finite) be
intermediate fields of the separable closure over \(K\) that are finite over
\(K\), and \(B=\prod_i E_i\). The torus is the multiplicative Weil restriction
\(W=\operatorname{Res}_{B/K}\mathbf G_m\)
(`WeilGm.commGroupScheme (CommRingCat.of K) B`). The declarations of this
module take a witness `hW : IsInducedTorus W` that this presentation is an
induced torus. Depths are nonnegative reals, and the valuations behind
`depthModel` and the standard filtration are normalized over \(F\).

Write \(T(K)_r\) for `minimalCongruentPoints F W hW.isTorus r` and
\(\mathfrak t(K)_r\) for `minimalCongruentLie F W hW.isTorus r`, the Lie
lattice of the constructed smooth model `minimalCongruentModel`.

## The induced point comparison

`points_eq_standard_of_induced F S hS r` states that for every induced torus
\(S\) over \(K\) and every depth \(r\) the minimal congruent points
`minimalCongruentPoints F S hS.isTorus r` are the standard points
`localTorusFiltration F S hS.isTorus r`. It is
`minimalCongruentPoints_eq_localTorusFiltration_of_induced` of
`WeaklyInducedProof`, with the same proof term.

## Points and Lie lattices of the coefficient models

`depthModel_integralPoints_eq_minimalCongruent` states that for \(0<r\) the
integral points of `depthModel F E r` are \(T(K)_r\). The proof is a chain of
three published equalities:

1. `depthModel_integralPoints_positive`: the integral points of
   `depthModel F E r` are `localGeometricCharacterCongruence F W r`;
2. `localTorusFiltration_eq_geometric_of_induced`: on an induced torus, at
   positive depth, this geometric-character subgroup is
   `localTorusFiltration F W hW.isTorus r`;
3. `points_eq_standard_of_induced`: this standard subgroup is \(T(K)_r\).

`depthModel_lieLattice_eq_minimalCongruent` states that for \(0<r\) the Lie
lattice of `depthModel F E r` is \(\mathfrak t(K)_r\). It is
`lieLattice_eq_minimalCongruentLie` applied to the smooth model
`depthModel F E r` (`depthModel_smooth`) and the point equality: a smooth
model with integral points \(T(K)_r\) has Lie lattice \(\mathfrak t(K)_r\).

## The quotient isomorphism

For \(0<r\le s\le 2r\), `minimalCongruentMoyPrasadOfWeil F E hW r s` is a
group isomorphism from `minimalCongruentQuotient F W hW.isTorus r s`, the
quotient of \(T(K)_r\) by its intersection with \(T(K)_s\), to the additive
group of `minimalCongruentLieQuotient F W hW.isTorus r s`, the quotient of
\(\mathfrak t(K)_r\) by its intersection with \(\mathfrak t(K)_s\), written
multiplicatively with `Multiplicative`. It is the composite of

1. the isomorphism of point quotients given by the equalities of
   `depthModel_integralPoints_eq_minimalCongruent` at \(r\) and at \(s\)
   (`MulEquiv.subgroupCongr`, `QuotientGroup.congr`);
2. `depthModelMoyPrasadEquiv F E r s`;
3. the isomorphism of Lie quotients given by the equalities of
   `depthModel_lieLattice_eq_minimalCongruent` at \(r\) and at \(s\)
   (`LinearEquiv.ofEq`, `Submodule.Quotient.equiv`).

Both depths are positive because \(0<r\le s\), so the comparisons apply at
both. The case \(s=r\) is included, where both quotients are trivial.

`minimalCongruentWeilDifference F E hW r hr g` is the element of
\(\mathfrak t(K)_r\) with the same underlying tangent vector as
`depthModelDifference F E r` applied to \(g\in T(K)_r\), viewed as an integral
point of `depthModel F E r`.
`minimalCongruentWeilDifference_coordinate` states that its Lie coordinates
`depthLieCoordinates F E` are the coefficients
`WeilGm.rationalUnitsEquiv K B g` of the point minus one. It is
`depthModelDifference_coordinate`, since both congruences keep the underlying
point and tangent vector. `minimalCongruentMoyPrasadOfWeil_mk` states that the
class of \(g\) maps to the class of `minimalCongruentWeilDifference F E hW r hr g`.
Its proof combines `depthModelMoyPrasadEquiv_mk` with the value of the Lie
quotient congruence on a class.

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023):

- Proposition B.6.9 and the paragraph of its proof on induced tori, printed
  pp. 673–674 (PDF pp. 704–705). The proposition is stated for \(r>0\) and
  \(r<s\le2r\), with \(\mathfrak t(k)_r=\operatorname{Lie}(T^{\mathrm{std}}_r)\).
  For a Weil restriction of a split torus the proof reduces to the map
  \(1+x\mapsto x\) on \((1+\mathfrak m^r)/(1+\mathfrak m^s)\) for the extended
  valuation, factor by factor. The isomorphism here is that construction for
  \(\operatorname{Res}_{B/K}\mathbf G_m\), carried to the minimal congruent
  filtration.
- Corollary B.10.13, printed pp. 691–692 (PDF pp. 722–723): the minimal
  congruent and standard filtrations agree on weakly induced, in particular
  induced, tori. This is the point comparison above.
- Corollary 2.10.11, printed p. 124 (PDF p. 155): smooth integral models are
  determined by their integral points, which gives the Lie lattice comparison
  through `lieLattice_eq_minimalCongruentLie`.

Literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
