# Reduction of the admissibility of the CM λ-adic tower to finite level

This module proves that the conclusion of
`Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.CMHarrisLambdaTowerAdmissibleContinuousStatement`
(module [HarrisTaylorCMLambdaAdmissibleStatement](HarrisTaylorCMLambdaAdmissibleStatement.md))
follows from three statements about the individual small levels. It does not
prove that proposition outright: the three inputs are hypotheses of the
final theorem.

## Objects

The binders are those of the module
[HarrisTaylorCMLambdaTower](HarrisTaylorCMLambdaTower.md): the CM data `D`, the
Harris signature charts `C`, the named construction premises, the
representability premise `q`, `existence`, `geometry`, coarse rigidity `hRigid`,
the coefficient representation `ρ` over a number field `K`, a finite place `p`
of `ℚ`, a place `l` of `K` above `p` with completion `K_λ =
FiniteCompletion K l.1`, and a degree `degree = d`. Write `H` for the functor
`cmHarrisLambdaLevelCohomology … l degree` on small CM levels, whose value at
`U` is the `λ`-adic cohomology `H^d(S_U ×_F F̄, W)_λ` with its action of
`Γ = Gal(F̄/F)`. The tower is `towerAction H hH` (`hH` is
`isLevelTrivial_cmHarrisLambdaLevelCohomology`), which is
`cmHarrisLambdaTowerCohomology`.

## Results

- `towerFixedVectorComparison_of_smallCMNormalInvariants`: a general lemma for
  any level-trivial presheaf `H` on `SmallCMLevel D` with values in vector
  spaces over a field `R` with an action of a monoid `Γ`. It takes two
  hypotheses, for all small levels `V ≤ U` with `V` normal in `U`:
  `hinj`, that restriction `H(U) → H(V)` is injective, and `hinv`, that every
  `y ∈ H(V)` fixed by all arrows `smallCMNormalInverseArrow D U V hVU g`
  (`g ∈ U`, element `g⁻¹`) is the restriction of a class of `H(U)`. It
  concludes `TowerFixedVectorComparison H`. Proof: apply
  `fixedVectorComparison_of_normal` (module
  [RestrictedLevelNormalInvariants](../RestrictedLevelNormalInvariants.md)) to
  `H` followed by the forgetful functor. An arrow `V ⟶ V` whose element lies in
  `U` fixes `y` there. The arrows `smallCMNormalInverseArrow D U V hVU g` are
  of this kind, because their element `g⁻¹` lies in `U`
  (`smallCMNormalInverseArrow_element`). The lemma is stated over a field
  rather than a commutative ring so that it applies to the `λ`-adic cohomology
  with the field structure of `K_λ` as given.
- `cmHarrisLambda_injective_of_normalInvariants` and
  `cmHarrisLambda_mem_range_of_normalInvariants`: the two halves of
  `CMHarrisLambdaNormalInvariantsStatement` (module
  [HarrisTaylorCMLambdaNormalInvariantsStatement](HarrisTaylorCMLambdaNormalInvariantsStatement.md)),
  rewritten as the hypotheses `hinj` and `hinv` for `H`. The second one reads
  the equality of the image with the set of fixed classes as one inclusion.
- `cmHarrisLambdaTowerFixedVectorComparison_of_normalInvariants`:
  `CMHarrisLambdaNormalInvariantsStatement` implies
  `CMHarrisLambdaTowerFixedVectorComparison`.
- `cmHarrisLambdaTowerAdmissibleContinuous_of_levels`: assume
  1. `hN : CMHarrisLambdaNormalInvariantsStatement`;
  2. `hfin`: if `A` is a division algebra, every `H(U)` is finite-dimensional
     over `K_λ`;
  3. `hcont`: if `A` is a division algebra, every `H(U)` has continuous Galois
     orbits (`HasContinuousOrbits`, for the module topology over `K_λ`).

  Then `CMHarrisLambdaTowerAdmissibleContinuousStatement` holds. Proof: given
  that `A` is a division algebra, the fixed-vector comparison comes from `hN`
  as above. Admissibility then follows from `hfin` by
  `isAdmissible_towerAction`, and continuity on the vectors fixed by each
  compact open subgroup follows from `hcont` by
  `hasContinuousOrbits_towerCompactOpenFixedVectors` (both in the module
  [HarrisTaylorCMSmallLevelTowerAdmissible](HarrisTaylorCMSmallLevelTowerAdmissible.md)).
  `K_λ` is a field, hence noetherian, and there is a small level
  (`CentralSimpleUnitaryData.nonempty_smallLevelCategory`, module
  `Langlands.Shimura.Unitary.FiniteAdelicCompactOpenLevels`).

The declarations `cmHarrisLambda_mem_range_of_normalInvariants` and
`cmHarrisLambdaTowerFixedVectorComparison_of_normalInvariants` raise
`maxHeartbeats` to 400000, because the kernel check of their terms exceeds the
default limit.

## Mathematical origin

Harris–Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*
(2001), III.2, pp. 96–97, derive the admissibility of the colimit
`H^i(X, L_ξ) = lim→_U H^i(X_U ×_F F^ac, L_ξ)` and the continuity of its
Galois action from two facts at finite level. The first is the comparison
`H^i(X_U ×_F F^ac, L_ξ) ≅ H^i(X_V ×_F F^ac, L_ξ)^{U/V}` for `V` normal in
`U`, which `CMHarrisLambdaNormalInvariantsStatement` states. The second is
that each finite-level group is a finite-dimensional continuous
representation of the Galois group. This module carries out that
derivation for the Library's `λ`-adic tower. It assumes both facts and does
not prove them.
