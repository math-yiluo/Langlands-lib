# Tangent character values on the Lie filtration of an induced torus

The module `Langlands.Geometry.Building.TorusFiltration.InducedLieCharacterDepth`
proves that on an induced torus every tangent vector of the depth-\(s\) Lie
lattice has tangent character values of depth at least \(s\).

## Notation

Let \(F\) be a nonarchimedean local field, \(\Omega\) = `SeparableClosure F`,
\(K\) = `inertiaFixedField F`, \(O\) = `fixedFieldIntegers F`, and \(\nu\)
the additive valuation on \(\Omega\) normalized on \(F\)
(`algebraicExtensionAddValuation F Ω`). For a commutative group scheme
\(U\) over \(K\), \(U_\Omega\) is its base change along \(K\to\Omega\);
`torusGeometricTangent F U Y` extends a tangent vector
\(Y\in\operatorname{Lie}(U)\) (`GenericLie O U.toGrp`) to a point of
\(U_\Omega\) over \(\Omega[\varepsilon]\), and for a character \(\chi\) of
\(U_\Omega\), \(d\chi(Y)\) denotes the \(\varepsilon\)-coefficient of
`Lie.characterValue χ` at that point. For an induced torus \(U\)
(`hU : IsInducedTorus U`) and \(s\ge0\), \(\mathfrak u(K)_s\) =
`minimalCongruentLie F U hU.isTorus s`.

## Main statements

- `tangentCharacter_depth_of_mem_minimalCongruentLie`: if \(U\) is an
  induced torus, \(0<s\) and \(Y\in\mathfrak u(K)_s\), then
  \[
  \nu\bigl(d\chi(Y)\bigr)\ \ge\ s
  \]
  for every character \(\chi\) of \(U_\Omega\).
- `torusMoyPrasadCharacterRelation_one_of_mem`: the same bound in the
  form of the Library's relation `TorusMoyPrasadCharacterRelation F U s 1 Y`
  of the module `GeometricTorusDifference` (with the identity point,
  \(\chi(1)-1-d\chi(Y)=-d\chi(Y)\)).
- `InducedLieCharacterDepthStatement` is this relation form as a
  proposition, quantified over the local field \(F\), the induced torus
  \(U\) over \(K\) with affine underlying scheme, the depth \(0<s\) and
  \(Y\in\mathfrak u(K)_s\); the theorem `inducedLieCharacterDepth` proves
  it by `torusMoyPrasadCharacterRelation_one_of_mem`.

The converse direction, that two tangent vectors in the relation with the
same point differ by an element of \(\mathfrak u(K)_s\), is
`sub_mem_minimalCongruentLie_of_induced_characterRelation` in the module
`InducedMoyPrasadNaturality`. Applied for \(0<s\) to the identity point
and the tangent vectors \(Y\) and \(0\), it shows that a tangent vector
with \(\nu(d\chi(Y))\ge s\) for all \(\chi\) lies in
\(\mathfrak u(K)_s\); together the two results describe \(\mathfrak u(K)_s\)
by the depths of tangent character values.

## Proofs

**The Weil torus.** Let \(E_i\) (\(i\in I\), finite) be finite
intermediate fields of \(\Omega/K\), \(B=\prod_i E_i\) and
\(W=\operatorname{Res}_{B/K}\mathbf G_m\) (`WeilGm.commGroupScheme`), and
let \(J\) be the set of pairs \((i,\tau)\) with
\(\tau\colon E_i\to\Omega\) a \(K\)-embedding. The theorem
`InducedTorusShallow.tangentCharacter_depth_of_mem` proves the bound on
\(W\) (the hypothesis `hW : IsInducedTorus W` only provides the torus
structure used to form the lattice).

1. By `depthModel_lieLattice_eq_minimalCongruent` (module
   `InducedMoyPrasad`) and `mem_depthModel_lieLattice_iff` (module
   `InducedDepthMoyPrasad`), \(Y\in\mathfrak w(K)_s\) means that every
   coordinate \(y_i\in E_i\) of \(Y\) (`depthLieCoordinates`) has
   \(\nu(y_i)\ge s\).
2. The splitting \(d\colon W_\Omega\cong\mathbf G_m^J\) is
   `WeilGm.commDecompositionIso` for the coefficient splitting
   `geometricCoefficientEquiv F E`,
   \(\Omega\otimes_K B\cong\Omega^J\), \(c\otimes b\mapsto(c\,\tau(b_i))\).
   By `WeilGm.decompositionIso_lie_baseChange` (module
   `WeilSplitLieComparison`), \(d\) carries the extended tangent point of
   \(Y\) to the infinitesimal point of \(\mathbf G_m^J\) with coordinates
   \(v_{(i,\tau)}=\tau(y_i)\) (private `tangent_splitCoordinates`).
3. Write \(\chi=\chi'\circ d\) with \(\chi'=\chi\circ d^{-1}\) a character
   of \(\mathbf G_m^J\) with exponents \(n_j\). Then
   `Lie.characterValue_comp` and `splitTorus.characterValue_infinitesimalPoint`
   (module `GroupScheme/Torus/ZeroDifferential`) give
   \(d\chi(Y)=\sum_{j\in J}n_j\,v_j\).
4. Each embedding preserves the value:
   \(\nu(\tau(y_i))=\nu(y_i)\) (private `embedding_value`, from
   `MaximalUnramified.coordinateEmbedding_preserves_value` in the module
   `KPLocalWeilRestrictionCongruence`, applied to \(\tau\) and to the
   inclusion \(E_i\subseteq\Omega\)). Integer multiples do not lower a
   lower bound of an additive valuation (private
   `le_addValuation_intCast_mul`, by induction on the integer), and
   `AddValuation.map_le_sum` bounds the sum.

`InducedTorusShallow.characterRelation_one_of_mem` restates the bound as the
relation with the identity point: `torusGeometricPoint F W 1 = 1` since it
is built from group homomorphisms, and
`CocharacterDatum.characterValue_one` gives \(\chi(1)=1\).

**An arbitrary induced torus.** For `torusMoyPrasadCharacterRelation_one_of_mem`,
choose an induced Weil presentation \(P\) of \(U\)
(`nonemptyInducedWeilPresentation`, module `InducedMoyPrasadTransport`),
an isomorphism \(e\colon U\cong W\) onto the Weil torus of a family
\(E_i\). The Weil torus is induced (private `isInducedTorus_of_iso`, from
`IsInducedTorus.of_iso`). The differential of \(e\) maps
\(\mathfrak u(K)_s\) into \(\mathfrak w(K)_s\)
(`map_minimalCongruentLie_le`, module `TorusFiltration/Lie`), the Weil
case gives the relation for \((1,de(Y))\), and
`TorusMoyPrasadCharacterRelation.map` along \(e^{-1}\) returns it to
\((e^{-1}(1),\,de^{-1}(de(Y)))=(1,Y)\) (`GenericLie.map_comp`,
`GenericLie.map_id`). `tangentCharacter_depth_of_mem_minimalCongruentLie`
unfolds the relation at the identity point back to the bound on
\(d\chi(Y)\).

## Source

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Proposition
B.6.9 and the paragraph of its proof on induced tori, printed pp. 673–674
(PDF pp. 704–705). For \(T=\operatorname{Res}_{\ell/k}S\) with \(S\)
split, the proof identifies \(\mathfrak t(k)_r\) with \(\mathfrak s(\ell)_r\)
for the extended valuation, that is, with the tangent vectors whose
coordinates have value at least \(r\). The present module derives from
that coordinate description the statement about characters over the
separable closure: the differential of a character at the identity takes
the value \(d\chi(Y)=\sum_{j=(i,\tau)\in J}n_j\,\tau(y_i)\), where the
integers \(n_j\) are the exponents of the corresponding split character,
and \(\nu(\tau(y_i))=\nu(y_i)\). Literature ID `kaletha-prasad-2023-bruhat-tits-new-approach`,
SHA-256 `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
