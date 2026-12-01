# Geometric characters and the first-order torus comparison

Let \(F\) be a nonarchimedean local field, of either characteristic,
\(\Omega\) the fixed separable closure `SeparableClosure F`,
\(K\subseteq\Omega\) the maximal unramified extension `inertiaFixedField F`
and \(O\) its valuation ring `fixedFieldIntegers F`. Write \(\nu\) for
`algebraicExtensionAddValuation F Ω`, the additive valuation on \(\Omega\)
normalized so that a uniformizer of \(F\) has value \(1\). Depths are
nonnegative reals.

## The relation

Let \(T\) be a commutative group scheme over \(\operatorname{Spec} K\) with
affine structure morphism, and \(T_\Omega\) its base change along
\(K\subseteq\Omega\).

- `torusGeometricPoint F T g` is the extension of a \(K\)-point \(g\) to an
  \(\Omega\)-point of \(T_\Omega\): `rationalExtend K Ω` followed by the
  identification `rationalCoeffEquiv` of rational points with affine points.
- `torusGeometricTangent F T X` is the extension of a tangent vector
  \(X\in\operatorname{Lie}(T)\) (`GenericLie O T.toGrp`, the actual kernel of
  \(T(K[\varepsilon])\to T(K)\)): its dual-number point is pushed along
  \(K[\varepsilon]\to\Omega[\varepsilon]\) by `lieKernelMapLinear` and
  identified with a tangent vector of \(T_\Omega\) by
  `Lie.kernelBaseChangeLinearEquiv`.
- `TorusMoyPrasadCharacterRelation F T s g X` states that for every
  character \(\chi\colon T_\Omega\to\mathbf G_{m,\Omega}\)
  (`characterLattice` of the base change)
  \[
  \nu\bigl(\chi(g)-1-d\chi(X)\bigr)\ \ge\ s .
  \]
  Here \(\chi(g)\in\Omega^\times\) is `Lie.characterValue` at the extended
  point, and \(d\chi(X)\in\Omega\) is the coefficient of \(\varepsilon\) in
  the value \(\chi(1+\varepsilon X)\in\Omega[\varepsilon]^\times\) at the
  extended dual-number point.

The definition does not use that \(T\) is a torus; for a torus it is the
condition that the class of \(X\) is the first-order approximation of \(g\)
on every character.

`TorusMoyPrasadCharacterRelation.map` states that for a homomorphism
\(f\colon T\to U\) of such group schemes, the relation for \((g,X)\) at
depth \(s\) implies the relation for \((f(g),df(X))\) at depth \(s\), where
\(f(g)\) is `rationalPoints.map` and \(df(X)\) is `GenericLie.map`. The
private lemmas `torusGeometricPoint_map` and `torusGeometricTangent_map`
show that extension to \(\Omega\) commutes with \(f\) on points
(`rationalExtend_map`, `rationalCoeffEquiv_map`) and on tangent vectors
(`Lie.kernelBaseChangeLinearEquiv_target`, `lieKernelTargetLinear_map`).
A character \(\chi\) of \(U_\Omega\) pulls back to the character
\(\chi\circ f_\Omega\) of \(T_\Omega\) (in Lean `f_Ω ≫ χ`), and the values
of \(\chi\circ f_\Omega\) at the extended point and tangent point of
\((g,X)\) are the values of \(\chi\) at their images under \(f_\Omega\)
(`Lie.characterValue_comp`).

## Induced Weil presentations

As in the module `InducedMoyPrasad`, let \(I\) be a finite index type,
possibly empty, \(E_i\) intermediate fields of \(\Omega/K\) finite over
\(K\), \(B=\prod_i E_i\), and
\(W=\operatorname{Res}_{B/K}\mathbf G_m\)
(`WeilGm.commGroupScheme (CommRingCat.of K) B`) with a witness
`hW : IsInducedTorus W`. Write \(J=\coprod_i\operatorname{Hom}_K(E_i,\Omega)\).

`minimalCongruentWeilDifference_characterRelation` states: for \(0<r\),
\(s\le 2r\) and \(g\) in `minimalCongruentPoints F W hW.isTorus r`, the
relation at depth \(s\) holds for \(g\) and the tangent vector
`minimalCongruentWeilDifference F E hW r hr g`, whose Lie coordinates are
the coefficients of \(g\) minus one. When moreover \(r\le s\), its class is
the image of the class of \(g\) under `minimalCongruentMoyPrasadOfWeil`
(`minimalCongruentMoyPrasadOfWeil_mk`).

Proof. The algebra isomorphism
`geometricCoefficientEquiv F E` \(:\Omega\otimes_K B\simeq\Omega^J\),
\(c\otimes b\mapsto(c\,\tau(b_i))_{(i,\tau)}\), gives through
`WeilGm.commDecompositionIso` an isomorphism of \(W_\Omega\) with the split
torus \(\mathbf G_m^J\). Under it:

1. the extended point has coordinates \(\tau(g_i)\), where \(g_i\in E_i\)
   are the coefficients `WeilGm.rationalUnitsEquiv K B g`
   (`WeilGm.decomposition_rational_coordinate`,
   `WeilGm.extensionUnitsEquiv_extend`);
2. the extended tangent vector is the infinitesimal point
   `splitTorus.infinitesimalPoint` with coordinates \(\tau(X_i)\), where
   \(X_i\) are the Lie coordinates `depthLieCoordinates F E X`
   (`WeilGm.decompositionIso_lie_baseChange` of the module
   `WeilSplitLieComparison`).

At positive depth \(g\) lies in `localGeometricCharacterCongruence F W r`
(`depthModel_integralPoints_positive`,
`depthModel_integralPoints_eq_minimalCongruent`), so
\(\nu(g_i-1)\ge r\) for all \(i\) (`mem_geometricCharacterCongruence_iff`).
The \(K\)-embeddings \(\tau\) preserve \(\nu\)
(`MaximalUnramified.coordinateEmbedding_preserves_value`), so
\(\nu(\tau(g_i)-1)\ge r\). By `minimalCongruentWeilDifference_coordinate`
the tangent coordinates are \(X_i=g_i-1\). Every character of \(W_\Omega\)
is the transport of a character of \(\mathbf G_m^J\), and
`splitCharacter_difference_depth` of the module
`InducedMoyPrasadCharacters` gives the bound for every character of the
split torus, with integral exponents of either sign.

`sub_mem_minimalCongruentLie_of_characterRelation` states: for \(0<s\), a
\(K\)-point \(g\) of \(W\) and tangent vectors \(X,Y\) such that the relation
at depth \(s\) holds for \((g,X)\) and for \((g,Y)\), the difference \(X-Y\)
lies in `minimalCongruentLie F W hW.isTorus s`.

Proof. For each \(i\), let \(\chi_i\) be the character of \(W_\Omega\) given
by the coordinate of \(\mathbf G_m^J\) at the inclusion
\(E_i\subseteq\Omega\). Then \(d\chi_i(Z)=Z_i\) for every tangent vector
\(Z\). The two relations give
\(\nu(\chi_i(g)-1-X_i)\ge s\) and \(\nu(\chi_i(g)-1-Y_i)\ge s\), hence
\(\nu(X_i-Y_i)\ge s\). By `mem_depthModel_lieLattice_iff` and
`depthModel_lieLattice_eq_minimalCongruent` (here \(s>0\) is used), this is
membership of \(X-Y\) in the minimal congruent Lie lattice at depth \(s\).

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Proposition
B.6.9 and its proof, printed pp. 673–674 (PDF pp. 704–705). For a split
torus the proof tensors the map \(1+x\mapsto x\) on
\((1+\mathfrak m^r)/(1+\mathfrak m^s)\) with the cocharacter lattice, so a
point with coordinates \(1+x_i\) corresponds to the tangent vector with
coordinates \(x_i\); on every character \(\chi\) this reads
\(\chi(g)-1\equiv d\chi(X)\) modulo depth \(s\). For an induced torus the
proof shows that the isomorphism does not depend on the presentation as a
product of Weil restrictions, and is functorial, by checking that it is the
restriction of the isomorphism for the torus split over a larger field.
`TorusMoyPrasadCharacterRelation` is that split test, read on all
characters over \(\Omega\);
`minimalCongruentWeilDifference_characterRelation` shows that the
comparison of a fixed induced Weil presentation passes it, and
`sub_mem_minimalCongruentLie_of_characterRelation` shows that the test
determines the tangent vector modulo the depth-\(s\) Lie lattice. This file
does not state the independence of the presentation itself. The minimal
congruent Lie lattice is identified with the Lie lattice of the depth
model through the point comparison of Corollary B.10.13, printed
pp. 691–692 (PDF pp. 722–723), as described in the module
`InducedMoyPrasad`.

Literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
