# Regularized central measures from Casimir multipliers: proof

Module `Langlands.Representation.RealReductive.RegularizedMeasureFromMultiplierProof`.

The module proves `RegularizedMeasureFromMultiplierStatement R`: the Casimir multipliers of
`KFiniteMultiplierStatement R` regularize a central `K`-finite measure `φ dk` on `K` into a
smooth, compactly supported, bi-`K`-finite function near `K` with the same traces on
admissible representations of finite length. The argument is Labesse's (1991, Proposition 4),
with Arthur's multipliers.

## Statements

Section on subgroups (for a group `G` with a topology):

- `coe_subgroup_inclusion_self`: the inclusion of a subgroup into itself is the identity.
- `isHaarMeasure_map_inclusion`: if `H₁ = H₂` are subgroups with their Borel structures, the
  image of a Haar measure on `H₁` under the identification `H₁ → H₂` is a Haar measure.
- `hasTraceOn_of_map_inclusion`: in the same situation, a trace of `π(f dμ')` on `H₂`, for the
  image `μ'` of `μ`, is a trace of `π(f dμ)` on `H₁`.

`regularizedMeasureFromMultiplier R : RegularizedMeasureFromMultiplierStatement R`.

The proof uses, besides the statement's hypotheses, these results of the Library:

- `cartanTubeNeighborhood` (`CartanTubeNeighborhoodStatement R`): every neighbourhood `W` of
  `K` contains `R.cartanTube B r` for all radii `|r| < ε`, for some `ε > 0`.
- `hasTraceOn_top_of_hasFiniteLength` (passage to finite length): for a Haar measure `μ` on
  `⊤`, a bi-`K`-finite test function `f` and a function `h₁`, if every trace of `h₁ dk` on an
  irreducible admissible Harish-Chandra module is a trace of `f dμ`, the same holds on every
  admissible representation whose Harish-Chandra module has finite length.
- `hasTraceOn_top_of_densityOperator` (the trace of a scalar action): if `f` is continuous
  with compact support, `h` is continuous on `K`, and every operator of `f dμ` acts on the
  `K`-finite vectors as `t` times the action of the distribution `h dk`, then a trace `c` of
  `h dk` gives the trace `t * c` of `f dμ`.
- `exists_hasSpecifiedInfinitesimalCharacter_of_isIrreducible`: for `R` of inner type, an
  irreducible admissible Harish-Chandra module has an infinitesimal character `χ`.
- `RealReductiveGroup.densityOperator_mem_kFiniteDistributionAlgebra`: the operator of a
  `K`-finite measure `h dk` lies in `R.kFiniteDistributionAlgebra`.
- `exists_hasTraceOn_maximalCompact_of_isKFiniteDensity` (module
  `Langlands.Representation.RealReductive.KFiniteDensityTrace`): `φ dk` has a trace on every
  admissible representation.

The proof does not use `TraceAdditivityStatement R`, which the statement provides: the passage
to finite length is `hasTraceOn_top_of_hasFiniteLength`.

## Proof

Assume `KFiniteMultiplierStatement R`, connectedness, `R.zeroGroup = ⊤`, an orthonormal basis
`Y` of `𝔤` for the trace form adapted to the Cartan decomposition with signs `s`, a central
`K`-finite continuous function `φ` on `K`, a number `c` with the vanishing hypothesis, a Haar
measure `μ` on `R.zeroGroup` and a neighbourhood `W` of `K`.

1. `G` is of inner type (`RealReductiveGroup.isInnerType_of_connectedSpace`).
2. `traceCasimirForm_spec` gives a Casimir form `B` whose form is the trace form
   `involutionInvariantForm R.dagger`. The signs satisfy `R.dagger (Y a) = s a • Y a` and
   `s a * s a = 1`, so `Y` is adapted to `B` (`CasimirForm.isAdaptedBasis_of_lieTraceForm`)
   and its Casimir element `Ω = R.casimir Y s` is central (`casimir_mem_envelopingCenter`).
3. The Haar measure `μ` on `R.zeroGroup` is carried to a Haar measure `μ'` on `⊤`
   (`isHaarMeasure_map_inclusion`).
4. `KFiniteMultiplierStatement R` is applied to the identity automorphism
   (`SmoothKAutomorphism.refl`, differential `LinearMap.id`), `B`, `Y`, `s` and `μ'`. It
   gives the maps `M α`, the property (M1) of their actions, the support property (M3), and
   by (M4) for `w₀ = c` a sequence of multipliers `α j` with radii tending to `0` and
   `H_{α j}(χ(Ω)) = 1` whenever `χ(Ω) = c`.
5. `cartanTubeNeighborhood` gives `ε > 0` with `R.cartanTube B r ⊆ W` for `|r| < ε`; an
   index `j` has `|(α j).radius| < ε`.
6. The regularized function is `f = M (α j) a₀`, for `a₀` the operator of `φ dk` in
   `R.kFiniteDistributionAlgebra`. It is a bi-`K`-finite test function, so it is smooth with
   compact support and its left `K`-translates span a finitely generated space; its support
   lies in `R.cartanTube B (α j).radius ⊆ W` by (M3).
7. Let `V` be admissible with a Harish-Chandra module of finite length. The trace `c₀` of
   `φ dk` on `V` exists by `exists_hasTraceOn_maximalCompact_of_isKFiniteDensity`. By
   `hasTraceOn_of_map_inclusion` it suffices that `c₀` is a trace of `f dμ'` on `⊤`, and by
   `hasTraceOn_top_of_hasFiniteLength` it suffices to show this for an irreducible `V'` and
   a trace `c'` of `φ dk` on `V'`.
8. `exists_hasSpecifiedInfinitesimalCharacter_of_isIrreducible` gives an infinitesimal
   character `χ` of `V'`. By (M1) every operator of `f dμ'` acts on the `K`-finite vectors
   as `H_{α j}(χ(Ω))` times the action of `φ dk`, so `hasTraceOn_top_of_densityOperator`
   gives the trace `H_{α j}(χ(Ω)) * c'` of `f dμ'`. If `χ(Ω) = c`, then `H_{α j}(χ(Ω)) = 1`.
   Otherwise `Ω` acts on `V'` by the scalar `χ(Ω) ≠ c`, the vanishing hypothesis gives the
   trace `0` of `φ dk`, so `c' = 0` by uniqueness of traces (`HasTraceOn.unique`) and both
   traces are `0`.

## Source

J.-P. Labesse, *Pseudo-coefficients très cuspidaux et K-théorie*, Math. Ann. 291 (1991),
§3, pp. 610–611, especially Proposition 4 on p. 611, treats regularization of measures
on `K`. The multiplier theorem for test functions and its support bound appear in
J. Arthur, *A Paley–Wiener theorem for real reductive groups*, Acta Math. 150 (1983),
Theorem III.4.2 and Corollaries III.4.3 and III.4.4, pp. 86–88.
