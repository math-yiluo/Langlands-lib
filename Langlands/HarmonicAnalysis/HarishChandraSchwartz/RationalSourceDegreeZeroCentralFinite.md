# Proposition VIII.4.1 from degree-zero operators at special-vertex compacts

Source: J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques
(d'après Harish-Chandra)*, J. Inst. Math. Jussieu 2 (2003), 235–333,
DOI [10.1017/S1474748003000082](https://doi.org/10.1017/S1474748003000082), literature ID
`waldspurger-2003-plancherel`. Relevant passages: Proposition VIII.4.1 and its proof, printed
pp. 327–330 (PDF pp. 93–96); the operator `f ↦ °f` of VIII.2, printed pp. 321–322
(PDF pp. 87–88).

The provenance of this module is **derived**. It contains no new analysis. It names one
proposition, `RationalSourceDegreeZeroCentralFiniteReductionStatement`, and proves it
(`rationalSourceDegreeZeroCentralFiniteReduction`), together with the supporting theorems
listed below.

## Why a transport is needed

The source works with one Schwartz space `C(G)`. The Library's actual Schwartz space
`RationalSchwartzSpace hKc hPK ρ` is defined from two auxiliary choices: the spherical function
`rationalXi hKc hPK` of a compact open subgroup `K` in an Iwasawa pair with the minimal
standard parabolic, and the height `rationalHeight ρ` of a matrix representation `ρ`. The
proposition `RationalCuspidalCentralProjectionFiniteStatement` (module
`RationalCuspidalCentralStatements`) quantifies over every such `K` and every closed `ρ`.

The proposition `RationalSourceDegreeZeroOperatorExistenceStatement` (module
`RationalSourceSynthesisReduction`) asserts an operator with the degree-zero laws
(`IsRationalDegreeZeroOperator`, module `RationalCuspidalUnitKernel`) for the mass-one Haar
measure `RationalDynamicSource.ambientHaar K hK` only when `K` is a special-vertex compact
(`WeakExpansion.IsSpecialVertexCompact`) and `ρ` is closed with
`K ≤ rationalHeightSubgroup ρ`. This module shows that the two conclusions of Proposition
VIII.4.1 do not depend on `K` or on the closed height `ρ`, so that the operator at one such
choice suffices for all of them.

## Setting

The field `F` is any nonarchimedean local field with finite residue field, in any
characteristic, in an arbitrary universe `u`. The group `G` is any affine, locally finite type
group scheme over `F`; the theorems that draw the conclusions of Proposition VIII.4.1 assume it
connected reductive, with no split or quasi-split assumption and including relative rank zero.
The torus `i` and cocharacter `ν` are fixed; `K`, `K'` are compact open subgroups in Iwasawa
pairs with `standardParabolicPoints i ν ∅`, and `ρ`, `τ` are matrix representations of `G` of
sizes `N`, `M`.

## Declarations

* `rationalSchwartzSubmodule_eq_of_closedHeights`: if `ρ` and `τ` are closed, the Schwartz
  submodules `schwartzSubmodule (rationalXi hKc hPK) (rationalHeight ρ)` and
  `schwartzSubmodule (rationalXi hKc hPK) (rationalHeight τ)` of the functions on `G(F)` are
  equal. Proof: `exists_one_add_rationalHeight_le` (module `RationalTemperedInduction`) bounds
  `1 + σ_τ` by a constant multiple of `1 + σ_ρ` and conversely, and
  `all_nu_lt_top_of_one_add_height_le_mul` (module `CompactHeightEnvelope`) turns each bound
  into finiteness of all Schwartz seminorms for the other height, at each level.
* `rationalCuspidalCentralLevelImage_eq_of_schwartzSubmodule_eq`: if the Schwartz submodules
  for `(K, ρ)` and `(K', τ)` are equal, then for every Haar measure `muA` on `A_G(F)`, character
  `χ` and subgroup `H` the raw level images
  `rationalCuspidalCentralLevelImage hKc hPK ρ muA χ H` and
  `rationalCuspidalCentralLevelImage hK'c hPK' τ muA χ H` are equal. Proof: the linear
  equivalence `Space.equivOfSubmoduleEq` (module `RationalCuspidalCompactComparison`) keeps
  each underlying function; membership in `rationalCuspidalLevel` (cuspidality and
  `H`-bi-invariance) and the central integral `centralProjection` depend only on that
  function.
* `rationalCuspidalCentralLevelImage_eq_of_closedHeights` and
  `rationalCuspidalCentralLevelSpan_eq_of_closedHeights`: for closed `ρ` and `τ`, the raw level
  image and the actual central level span at `(K, ρ)` equal those at `(K', τ)`. Proof: the
  previous two theorems, with the change of compact `rationalSchwartzSubmodule_eq` (module
  `XiCompactComparison`) at the height `τ`; the span is the span of the image.
* `IsRationalDegreeZeroOperator.centralProjectionFinite_of_closedHeights`: for connected
  reductive `G` with maximal split torus `i`, generic `ν`, closed `ρ` and `τ`, a split component
  `s`, a Haar measure `μG` and an operator `P` on `RationalSchwartzSpace hK'c hPK' τ` with
  `IsRationalDegreeZeroOperator hK'c hPK' τ μG P`: for every Haar measure `muA` on `A_G(F)`,
  continuous unitary character `χ` and compact open subgroup `H`, the carrier of
  `rationalCuspidalCentralLevelSpan hKc hPK ρ muA χ H.toSubgroup` equals
  `rationalCuspidalCentralLevelImage hKc hPK ρ muA χ H.toSubgroup` and the span is finite
  dimensional over `ℂ`. Proof: rewrite both objects at `(K', τ)` by the previous theorems and
  apply `IsRationalDegreeZeroOperator.centralProjectionFinite` (module
  `RationalDegreeZeroOperatorCentralFinite`).
* `RationalSourceDegreeZeroCentralFiniteReductionStatement` (entry declaration, a closed
  proposition): `RationalSourceDegreeZeroOperatorExistenceStatement` implies
  `RationalCuspidalCentralProjectionFiniteStatement`, both at universe `u`.
* `rationalSourceDegreeZeroCentralFiniteReduction`: proof of that proposition. At given
  `G, i, ν, K, ρ`, the theorem `hasSpecialPacketCompact` (module `RationalSpecialPacketCompact`)
  supplies a compact open `L` that is a special-vertex compact for `i` and `ν` and carries the
  parabolic point products; `isIwasawaPair_of_pointProductEqualities` (module `RationalWeights`)
  turns the product for the minimal parabolic into the Iwasawa pair. The theorem
  `rationalCompactHeightAdaptation` (module `RationalCompactHeightAdaptationProof`) supplies
  `g` with `ρ.conjugate g` closed and `L ≤ rationalHeightSubgroup (ρ.conjugate g)`. The
  premise then gives an operator with the degree-zero laws at `(L, ρ.conjugate g)` for
  `RationalDynamicSource.ambientHaar L hLc`, and
  `IsRationalDegreeZeroOperator.centralProjectionFinite_of_closedHeights` gives both
  conclusions at `(K, ρ)`.

## What this module does not contain

This module does not prove `RationalSourceDegreeZeroOperatorExistenceStatement`, and so does
not prove `RationalCuspidalCentralProjectionFiniteStatement`. The module
`RationalSourceSynthesisReduction` states the existence statement, together with
`RationalSourceSynthesisReductionStatement`, which derives it from
`RationalSourceSynthesisInputsStatement` (module `RationalSourceSynthesisInputs`).

## The rank recursion

`IsRationalDegreeZeroOperator.centralProjectionFinite_of_closedHeights` concerns one group: its
premise is an operator on the Schwartz space of the same group at one compact and one closed
height. No premise mentions another group, finiteness or reconstruction at the same rank,
`RationalCuspidalCentralProjectionFiniteStatement` or a dimension bound. In an induction on the
relative semisimple rank, Proposition VIII.4.1 for `G` at every compact and every closed height
follows as soon as the operator of VIII.2 with its laws has been obtained for `G` at one of
them.

## Dependencies

This module imports `RationalDegreeZeroOperatorCentralFinite`,
`RationalSourceSynthesisReduction`, `RationalSpecialPacketCompact`,
`RationalCompactHeightAdaptationProof`, `RationalCuspidalCompactComparison`,
`RationalTemperedInduction` and `CompactHeightEnvelope`, all in
`Langlands.HarmonicAnalysis.HarishChandraSchwartz`.
