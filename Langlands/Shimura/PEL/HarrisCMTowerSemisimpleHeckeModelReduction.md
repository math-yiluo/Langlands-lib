# The semisimple Hecke model of the Harris CM tower from three inputs

This module proves `CMHarrisTowerSemisimpleHeckeModelStatement` (of
`HarrisTaylorCMKottwitzHeckeModel`) for central simple unitary data of rank \(r + 1\),
assuming three propositions stated elsewhere in the Library: a complex uniformization of
the tower, the naturality of the comparison between \(\lambda\)-adic and Betti
cohomology, and the semisimplicity of the complexified Betti tower. The Library proves the
uniformization and the semisimplicity, and the last two sections supply these proofs. The
naturality statement remains a hypothesis of every theorem here that concludes
`CMHarrisTowerSemisimpleHeckeModelStatement`.

## Hecke compatibility of the scalar-extension comparison

`towerFixedVectorsBaseChangeEquivOfIso_hecke` (namespace
`Langlands.Shimura.SmallLevelGaloisTower`) concerns a level presheaf \(F\) of
\(k\)-modules and a level presheaf \(H\) of \(L\)-modules with an action of a monoid
\(\Gamma\), both level-trivial, together with a natural isomorphism
\(\alpha : L \otimes_k F \cong H\) of underlying presheaves. The comparison
`towerFixedVectorsBaseChangeEquivOfIso` from \(L \otimes_k\) (the \(K_U\)-fixed vectors of
the tower of \(F\)) to the \(K_U\)-fixed vectors of the tower of \(H\) intertwines the
scalar extension of the action of every element \(a\) of the level Hecke algebra over
\(k\) with the action of its image `changeCoefficientRing` \(a\) over \(L\). The proof
combines `fixedVectorsBaseChangeEquiv_hecke` (fixed vectors commute with scalar
extension, Hecke-equivariantly) with `fixedVectorsMap_heckeAct` applied to the
equivalence of tower representations `towerRepresentationBaseChangeEquivOfIso`.

## Vanishing in high degrees

- `exists_topologicalKrullDim_cmGeometricSchemeTower_le`: the geometric level
  \(\bar X_U = S_U \times_F \bar F\) has finite dimension \(d\). It is quasi-compact and of
  finite type over the algebraic closure of \(F\), and
  `Modules.SerreVanishing.finiteTopologicalDimension` applies.
- `subsingleton_cmHarrisLambdaCohomology_of_topologicalKrullDim_le`: if
  \(\dim \bar X_U \le d\), then \(H^i(\bar X_U, W)_\lambda = 0\) for every \(i > 2d\).
  Each torsion stage of the inverse system defining the \(\lambda\)-adic cohomology
  vanishes by `EtaleDerivedSections.torsionCohomologicalDimension`, the bound
  \(\operatorname{cd}(X) \le 2 \dim X\) for torsion sheaves on schemes of finite type
  over a separably closed field (SGA 4, Exposé X, Corollaire 4.3). The limit of zero
  modules is zero, and so is its extension of scalars to \(K_\lambda\).

These two results hold for every rank \(n\).

## The model

`cmHarrisBettiComponentTowerRepresentation D C ρ I i` is the smooth representation of
\(G(\mathbb A_f)\) on the Betti tower
\[
  \varinjlim_V \bigl(I \to H^i(\mathrm{Sh}_V(\mathbb C), W)\bigr)
\]
over \(K\), formed by `towerAction` from `cmHarrisBettiComponentLevelCohomology` with the
trivial action of `PUnit` and the level triviality
`isLevelTrivial_cmHarrisBettiComponentLevelCohomology`.

`cmHarrisTowerSemisimpleHeckeModel_of_inputs` takes the three inputs

- `hU : CMHarrisComplexUniformizationStatement …`,
- `hnat : CMHarrisLambdaBettiNaturalityStatement …`,
- `hss : CMHarrisComplexBettiTowerSemisimpleStatement D C ρ`,

and proves `CMHarrisTowerSemisimpleHeckeModelStatement` at the given level \(U\). After
the division hypothesis, choose a uniformization \(u\) with finite index set \(I\).

1. If no prime \(\ell\) carries the derived-category instances quantified in the
   statement, the comparison clause is vacuous and \(B_i = 0\) (`PUnit`) is a model.
2. Otherwise fix such an \(\ell_0\) and a place \(\lambda_0 \mid \ell_0\), and let \(d\)
   bound \(\dim \bar X_U\). The model is \(B_i\), the \(K_U\)-fixed vectors of
   `cmHarrisBettiComponentTowerRepresentation D C ρ I i`, with \(N_0 = 2d\) and the
   Hecke action `heckeAct`.
3. *Comparison.* For each \(\ell\), \(\lambda\) and \(i\), the naturality input gives a
   natural isomorphism between \(K_\lambda \otimes_K\) (the Betti level presheaf) and the
   underlying presheaf of `cmHarrisLambdaLevelCohomology`. Its inverse feeds
   `towerFixedVectorsBaseChangeEquivOfIso`, Hecke-compatible by the first section.
4. *Finiteness.* The \(\lambda_0\)-adic tower is admissible
   (`cmHarrisLambdaTowerAdmissibleContinuous`), so its \(K_U\)-fixed vectors are
   finite-dimensional over \(K_{\lambda_0}\); the comparison and
   `finite_of_finite_baseChange` give finiteness of \(B_i\) over \(K\).
5. *Vanishing.* For \(i > 2d\), `cmHarrisLambdaTowerFixedLegIso` identifies the
   \(K_U\)-fixed vectors of the \(\lambda_0\)-adic tower with the level cohomology at
   \(U\), which vanishes by the second section; `subsingleton_of_subsingleton_baseChange`
   transfers this to \(B_i\).
6. *Semisimplicity.* Choose an embedding \(K \to \mathbb C\) (`IsAlgClosed.lift`). The
   identity of presheaves `extensionUsingAlgebra_eq` gives, through
   `towerRepresentationBaseChangeEquivOfIso`, an equivalence between
   \(\mathbb C \otimes_K\) (the representation of
   `cmHarrisBettiComponentTowerRepresentation`) and the complexified Betti tower of
   `cmHarrisComplexBettiLevelCohomology`, which is semisimple by `hss`. Then
   `isSemisimpleRepresentation_of_equiv` and `isSemisimpleRepresentation_of_baseChange`
   give semisimplicity over \(K\), and
   `isSemisimpleModule_fixedVectors_of_isSemisimpleRepresentation` (characteristic zero,
   smooth action) makes \(B_i\) a semisimple module over the level Hecke algebra.

The theorem is stated for data of rank \(r + 1\), the rank at which
`cmHarrisComplexBettiLevelCohomology` is defined. Every central simple unitary datum has
rank \(n > 1\) (`CentralSimpleUnitaryData.rank_gt_one`), so \(n = r + 1\) with
\(r = n - 1\).

## Two remaining inputs

The semisimplicity input holds: it is `cmHarrisComplexBettiTowerSemisimple`.
`cmHarrisTowerSemisimpleHeckeModel_of_uniformization_and_naturality_succ` supplies it to
`cmHarrisTowerSemisimpleHeckeModel_of_inputs`, for data of rank \(r + 1\).
`cmHarrisTowerSemisimpleHeckeModel_of_uniformization_and_naturality` states the result for
data of any rank \(n\): it writes \(n = r + 1\) by `CentralSimpleUnitaryData.rank_gt_one` and
applies the previous theorem. It takes only `hU` and `hnat`.

## One input

The uniformization input holds too: it is `cmHarrisComplexUniformization` (of
`HarrisComplexUniformizationProof`). `cmHarrisTowerSemisimpleHeckeModel_of_naturality`
applies the previous theorem with this `hU`, so it takes only `hnat`, the
`CMHarrisLambdaBettiNaturalityStatement` for the same data. This module does not prove
that naturality statement.

The construction of the model follows the use of Matsushima's formula and the
comparison of Betti and étale cohomology in Kottwitz, *On the λ-adic representations
associated to some simple Shimura varieties*, Invent. Math. 108 (1992), p. 655, and
Harris and Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
§III.2, printed pp. 103–104.
