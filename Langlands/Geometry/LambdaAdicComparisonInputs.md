# Inputs for the λ-adic comparison

This module splits `LambdaAdicComparisonStatement` (module
`Langlands.Geometry.LambdaAdicComparison`) into separate statements.
`LambdaAdicComparisonReductionStatement` says that the conjunction of these
statements implies `LambdaAdicComparisonStatement`. The module states the
inputs and the reduction and proves none of them.

## How the split works

The fields of `ComparisonData P` fall into two kinds.

* Some fields depend only on canonical objects: the Library's inverse image
  `inverseImage f 𝒪`, the unit `levelUnit`, the functor `ambientRealization`,
  and the Library's étale `cohomology`. These are the fields
  `preservesLisse`, `finiteLevel` and `bounded` of `RealizationData`, and the
  fields `cohomologyNegative`, `finiteDimensional`, `eventuallyZero` and
  `stalkOffZero` of `ComparisonData`. Each is stated here as its own predicate.
* The remaining fields refer to the chosen isomorphisms `pullbackIso` of the
  realization data. They are the three data fields `pullbackIso`,
  `cohomologyIso` and `stalkIso` together with the equations `pullbackId`,
  `pullbackComp`, `cohomologyPullback`, `cohomologyEndomorphism`,
  `cohomologyTrace` and `stalkPullback`. They are kept together in one
  existence statement, `CoherentComparison`.

The second group is not split further into a statement about arbitrary
realization data. Compose each `pullbackIso f` with a natural automorphism
of `systemPullback f ⋙ realize Y`, chosen so that the identity and
composition equations still hold. This gives new realization data. A
cohomology or stalk comparison for the original isomorphisms need not be
compatible with the twisted ones. So the
comparisons are asked for together with the pullback isomorphisms they are
compatible with.

## The predicates

The ambient variables are those of `RealizationData`: a prime `ℓ`, a local
ring `𝒪` with an algebra `K`, a `CoefficientPresentation ℓ 𝒪 K` written `P`,
and a field `Ω` whose characteristic is a prime different from `ℓ`.

* `PreservesLisse 𝒪`: for every morphism of schemes `f : X ⟶ Y` and every
  lisse reduction system `S` on `Y`, the tower `S.obj ⋙ inverseImage f 𝒪` is a
  lisse reduction system. This is exactly the type of the field
  `preservesLisse`.
* `LevelUnitsIso P Ω`: on each separated finite-type scheme `X` over `Ω`, for
  each lisse system `S` on `X` and each level `n`, the component of
  `levelUnit P X` at the level `S_n` is an isomorphism. This is the field
  `finiteLevel`. The unit belongs to the adjunction between extension and
  restriction of scalars along `discreteToIntegral P X`. The constant integral
  coefficients map to the condensed ones along it.
* `AmbientBounded P Ω`: for `X` and `S` as above, the object
  `(ambientRealization P X).obj S` of the derived category of modules over
  the rational coefficient ring is bounded constructible. This is the field
  `bounded`.
* `CohomologyNegative P h`: given `h : AmbientBounded P Ω`, the compactly
  supported pro-étale cohomology `proEtaleCohomology ℓ X i` of the
  realization of `S` vanishes for every proper `X` and every `i < 0`. The
  realization is `realizationFunctor P X (h X)`.
* `StalkOffZero P h`: given `h : AmbientBounded P Ω`, the derived stalk
  `proEtaleStalk ℓ x i` of the realization of `S` vanishes for every geometric
  point `x : Spec Ω' ⟶ X` with `Ω'` separably closed of characteristic
  different from `ℓ`, and every `i ≠ 0`.
* `CohomologyFiniteDimensional 𝒪 K Ω`: for every proper `X` over `Ω`, every
  lisse system `S` on `X` and every `i : ℕ`, the space
  `lambdaSpace K (S.obj ⋙ cohomology X 𝒪 i)` is finite-dimensional over `K`.
  This space is \(K\otimes_{\mathcal O}\varprojlim_n H^i(X,S_n)\).
* `CohomologyEventuallyZero 𝒪 K Ω`: for `X` and `S` as in the previous item,
  there is `N` such that the same space is a subsingleton for every `i ≥ N`.

Since realization data contain the proof `bounded`, the realization
`D.realize X` of any `D : RealizationData P` is
`realizationFunctor P X (h X)` up to proof irrelevance. So
`CohomologyNegative P h` and `StalkOffZero P h` give the fields
`cohomologyNegative` and `stalkOffZero` for every `D`.

## The coherent comparison

`CohomologyStalkComparison P D` collects, for fixed `D : RealizationData P`,
the fields of `ComparisonData` that are not part of the realization and not
among the predicates above. These are `cohomologyIso`, `cohomologyPullback`,
`cohomologyEndomorphism`, `cohomologyTrace`, `stalkIso` and `stalkPullback`.
Each has the type of the field of `ComparisonData` with the same name, with
`realization` replaced by `D`. In particular `cohomologyTrace` compares
`inverseImageTrace` with the Galois covering trace `proEtaleTrace ℓ X Q hQ`
for the given finite geometric torsor `Q`.

`CoherentComparison P Ω` assumes `PreservesLisse 𝒪`, `LevelUnitsIso P Ω` and
`AmbientBounded P Ω`. It asserts that some `D : RealizationData P` has a
`CohomologyStalkComparison P D`. The three hypotheses give the property
fields of `D`. What remains to construct are the pullback isomorphisms with
their identity and composition equations and the comparisons compatible with
them.

## The statements in the target setting

`LisseInverseImageStatement` asserts `PreservesLisse 𝒪` for every local ring
`𝒪`. Each of the following statements asserts its predicate in every setting
of `LambdaAdicComparisonStatement`:

* `LevelUnitsIsoStatement`
* `AmbientBoundedStatement`
* `CohomologyNegativeStatement`, for every `h`
* `StalkOffZeroStatement`, for every `h`
* `CohomologyFiniteDimensionalStatement`
* `CohomologyEventuallyZeroStatement`
* `CoherentComparisonStatement`

In such a setting \(\Omega\) is an algebraic closure of a finite field \(k\)
and \(\mathcal O\) is a complete discrete valuation ring of characteristic zero
with finite residue field of characteristic \(\ell\ne\operatorname{char}k\).
\(K\) is its fraction field. The instances `Fact (ringChar Ω).Prime` and
`Fact (ringChar Ω ≠ ℓ)` are formed as in `LambdaAdicComparisonStatement`.

`LambdaAdicComparisonReductionStatement` says that these eight statements
together imply `LambdaAdicComparisonStatement`. The universe parameters
`wX`, `wY` and `wR` of the derived categories in the compatibility fields are
the same in `CoherentComparisonStatement` and in the target.

## Mathematical origin

The split follows the structure of Deligne's definition of λ-adic
cohomology. In *Rapport sur la formule des traces*, SGA 4½, 2.9–2.11
(printed pp. 84–85, `deligne-1977-sga4-half-cohomologie-etale`), the
λ-adic cohomology of a λ-adic sheaf on a separated finite-type scheme over
an algebraically closed field is the inverse limit of the cohomology of the
finite levels, tensored with the fraction field. The finite-dimensionality of
these spaces is 2.10 there, stated for compact supports. For proper `X` this
is `CohomologyFiniteDimensional`. `CohomologyEventuallyZero` is the vanishing
above the finite cohomological dimension of the levels.

Bhatt and Scholze, *The pro-étale topology for schemes*, §6.8
(`bhatt-scholze-2015-proetale-topology`, PDF pp. 58–60), treat
\(\mathcal O_E\)- and \(E\)-sheaves on the pro-étale site. Definition 6.8.3
calls a sheaf of \(\mathcal O_E\)-modules lisse if it is locally free of
finite rank. Proposition 6.8.4(1) identifies lisse \(\mathcal O_E\)-sheaves
with compatible systems of lisse \(\mathcal O_E/\varpi^n\)-sheaves, by
\(M\mapsto (M/\varpi^n M)_n\). Definitions 6.8.6 and 6.8.8 define
constructible sheaves and constructible complexes: bounded complexes whose
cohomology sheaves are constructible. The limit of the levels of a lisse
reduction system is the corresponding lisse \(\mathcal O_E\)-sheaf. Its
rationalization is a lisse sheaf placed in degree zero, so it is
constructible. This is the content of `AmbientBounded`, `StalkOffZero` and
`CohomologyNegative`.
`LevelUnitsIso` says that a finite level, which is killed by a power of the
maximal ideal, does not change when the constant integral coefficients are
replaced by the condensed ones. `PreservesLisse` is the stability of locally
constant sheaves and of geometric stalks under inverse image.
