# The level comparisons from the admissibility and continuity of the tower

The module `Langlands.Shimura.PEL.RightFrame.HarrisLevelComparisonsReductionProof`
(namespace `Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel.RightFrame`) proves
`CMHarrisLambdaLevelComparisonsReductionStatement.{wS, wR}` of
`HarrisMiddleDegreeGaloisStatement`, at the statement's universe parameters and with its
parameter telescope repeated verbatim: theorem `cmHarrisLambdaLevelComparisonsReduction`.

The statement says that the tower statement `CMHarrisLambdaTowerAdmissibleContinuousStatement`
(for every prime `ℓ`, every choice of the derived-category instances, every place `λ` of `K`
above `ℓ` and every degree `i`) implies `CMHarrisLambdaLevelComparisonsStatement` for the
same `K`, coefficient system `ρ` and small level `U`. This is the elementary part of
Harris–Taylor 2001, III.2 (printed pp. 96–97): the cohomology of a level is the space of
fixed vectors of the cohomology of the tower, and finiteness and continuity pass from the
tower to the level. The module proves no geometric input; it only derives the three
level-wise clauses from the tower statement.

## Two general lemmas

- `finite_fixedVectors_baseChangeHom`: for a field extension `M/K`, a representation `π`
  of a group `G` over `K` and a subgroup `H`, if the `H`-fixed vectors of `π` are
  finite-dimensional over `K`, then the `H`-fixed vectors of the extension of scalars
  `(Module.End.baseChangeHom K M V).toMonoidHom.comp π` are finite-dimensional over `M`.
  An element `g` of `G` acts on `M ⊗[K] V` by `1_M ⊗ π(g)`
  (`LinearMap.baseChange M (π g)`). The proof shows that the base change
  `M ⊗[K] V^H → (M ⊗[K] V)^H` of the inclusion is surjective. Choose a basis `b` of `M`
  over `K` and write a vector `t` of `M ⊗[K] V` as `Σ_i b_i ⊗ t_i`, with coefficients
  `e_i(t) = t_i ∈ V` (`TensorProduct.equivFinsuppOfBasisLeft`). The coefficient identity
  `e_i((1_M ⊗ π(g)) t) = π(g) e_i(t)` holds, so if `t` is `H`-fixed, every coefficient `t_i`
  is `H`-fixed, and `t` is the image of `Σ_i b_i ⊗ t_i ∈ M ⊗[K] V^H`. Finite dimensionality
  then follows from `Module.Finite.of_surjective`.
- `finite_linearMap_of_algebra`: over a field `k`, for a `k`-algebra `R` and two
  finite-dimensional spaces `X`, `Y` which are `R`-modules compatibly with `k`, the space
  `X →ₗ[R] Y` is finite-dimensional over `k`. Restriction of scalars
  (`LinearMap.restrictScalarsₗ`) embeds it `k`-linearly into `X →ₗ[k] Y`, which is
  finite-dimensional and hence Noetherian (`IsNoetherian.iff_fg`), and
  `Module.Finite.of_injective` applies.

## The proof of the reduction

Assume the tower statement, that `A` is a division algebra, and let `π_f` be an admissible
representation over `K`, `ℓ` a prime with the derived-category instances, `λ` a place
above `ℓ` and `i` a degree. The tower statement at `ℓ`, `λ`, `i` gives three facts:

1. the fixed-vector comparison `CMHarrisLambdaTowerFixedVectorComparison` in degree `i`;
2. the admissibility of the tower cohomology `H^i(S, W)_λ`
   (`cmHarrisLambdaTowerCohomology`);
3. for every compact open level `J`, continuity of the Galois action on the `J`-fixed
   vectors of the tower cohomology (`ContinuousGaloisAction.HasContinuousOrbits` of
   `LevelHecke.fixedVectorsActionFunctor`).

The three clauses of `CMHarrisLambdaLevelComparisonsStatement` follow.

- **Fixed-vector comparison.** It is fact 1.
- **Continuity.** Fact 1 provides the Galois-equivariant isomorphism
  `cmHarrisLambdaTowerFixedLegIso` from the level cohomology `H^i(S_U, W)_λ` to the
  fixed vectors of the tower cohomology under the level `inverseOpposite U.obj`. Its
  inverse is a surjective `K_λ`-linear map which commutes with the Galois action, so
  `ContinuousGaloisAction.hasContinuousOrbits_of_surjective` carries fact 3 at the level
  `inverseOpposite U.obj` to `CMHarrisLambdaCohomologyContinuous`.
- **Finite multiplicity space.** The multiplicity space is
  `Hom_{H(U)}((π_f ⊗ K_λ)^U, H^i(S, W)_λ^U)`, with `H(U)` the Hecke algebra
  `LevelHecke.LevelHeckeAlgebra K_λ U` of the level. Its source is finite-dimensional:
  `π_f` is admissible, so `π_f^U` is finite-dimensional over `K`, and
  `finite_fixedVectors_baseChangeHom` passes to the extension of scalars to `K_λ`. Its
  target is finite-dimensional: by fact 2 the `U`-fixed vectors of the tower cohomology are
  finite-dimensional, so is the level cohomology, its image under the surjective inverse
  of `cmHarrisLambdaTowerFixedLegIso`, and the library lemma
  `finite_towerExtendScalarsFixedVectors` (with the level triviality
  `isLevelTrivial_cmHarrisLambdaLevelCohomology` and fact 1) gives the finiteness of the
  `U`-fixed vectors of `cmHarrisLambdaTowerExtendScalars … K_λ`, the tower cohomology
  `H^i(S, W)_λ ⊗_{K_λ} K_λ` in which the statement takes the target. Then
  `finite_linearMap_of_algebra` with `k = K_λ` and `R = H(U)` concludes.

## Sources

- M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*,
  Annals of Mathematics Studies 151 (2001), III.2, printed pp. 96–97.
- R. E. Kottwitz, *On the λ-adic representations associated to some simple Shimura
  varieties*, Invent. Math. 108 (1992), printed pp. 655–657.
