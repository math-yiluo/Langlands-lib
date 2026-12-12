# Inputs for the coherent realization data

`CoherentComparisonStatement` (module
`Langlands.Geometry.LambdaAdicComparisonInputs`) asks for realization data
with coherent pullback isomorphisms, together with cohomology and stalk
comparisons compatible with them. This module states four inputs about one
specific choice of pullback isomorphisms, the canonical comparison
`realizationPullbackMap` (module `Langlands.Geometry.LambdaAdicRealizationPullback`).
`CoherentComparisonReductionStatement` says that the four inputs imply
`CoherentComparisonStatement`. The module states the inputs and the reduction
and proves none of them.

## Why the inputs refer to the canonical comparison

The module `Langlands.Geometry.LambdaAdicComparisonInputs` explains why the
comparisons cannot be asked for separately for arbitrary realization data:
twisting the pullback isomorphisms by natural automorphisms gives new
realization data, and a comparison compatible with the old isomorphisms need
not be compatible with the new ones. The inputs here avoid this. Each input
concerns the canonical map `realizationPullbackMap`, or realization data
whose pullback isomorphisms are equal to it.

## The predicates

The ambient variables are those of `RealizationData`: a prime `ℓ`, a local
ring `𝒪` with an algebra `K`, a `CoefficientPresentation ℓ 𝒪 K` written `P`,
and a field `Ω` whose characteristic is a prime different from `ℓ`.
`SeparatedFiniteType Ω` is the type of separated finite-type schemes over
`Ω`, and `LisseSystems 𝒪 X` the category of lisse reduction systems on `X`.

* `CanonicalPullbackIsIso P Ω`: assume `PreservesLisse 𝒪`,
  `LevelUnitsIso P Ω` and `AmbientBounded P Ω`. Then for every morphism
  `f : Y.base ⟶ X.base` of separated finite-type schemes over `Ω` and every
  `S : LisseSystems 𝒪 X.base.left`, the component of
  `ambientPullbackMap P f.left` at `S.obj` is an isomorphism. This component
  is the canonical map
  \(f^*(\overline{\mathbb Q}_\ell\otimes^L\lim_n F_n)\to
  \overline{\mathbb Q}_\ell\otimes^L\lim_n f^*F_n\) in the derived category
  of \(\overline{\mathbb Q}_\ell\)-module objects on the pro-étale site of
  `Y.base.left`.
* `CanonicalPullbackCoherent P Ω`: for all proofs `hL : PreservesLisse 𝒪` and
  `hB : AmbientBounded P Ω`, and assuming `LevelUnitsIso P Ω`, the maps
  `realizationPullbackMap f (hB X) (hB Y) (hL f.left)` satisfy the two
  equations of `RealizationData`. They are the fields `pullbackId` and
  `pullbackComp`, with `pullbackIso f` replaced by
  `realizationPullbackMap f (hB X) (hB Y) (hL f.left)`. `pullbackId` compares
  the map for the identity with `boundedConstructibleUpperStarId` and
  `inverseImageId`. `pullbackComp` compares the map for `f ≫ g` with the maps
  for `f` and `g`, `boundedConstructibleUpperStarComp` and `inverseImageComp`.
* `RealizationData.HasCanonicalPullback D`: for every morphism
  `f : Y.base ⟶ X.base`, the morphism `(D.pullbackIso f).hom` equals
  `realizationPullbackMap f (D.bounded X) (D.bounded Y) (D.preservesLisse f.left)`.
* `CohomologyComparison P D` is a structure with the fields
  `cohomologyIso`, `cohomologyPullback`, `cohomologyEndomorphism` and
  `cohomologyTrace` of `CohomologyStalkComparison P D`, with the same types.
  The trace field uses `proEtaleTrace ℓ X Q hQ` for the action by inverse
  deck transformations on the finite geometric torsor `Q`.
  `StalkComparison P D` has the fields `stalkIso` and `stalkPullback`.
  Together they have exactly the fields of `CohomologyStalkComparison P D`.
* `CanonicalCohomologyComparison P Ω`: for all realization data `D` with
  `D.HasCanonicalPullback`, there is a `CohomologyComparison P D`.
* `CanonicalStalkComparison P Ω`: for all realization data `D` with
  `D.HasCanonicalPullback`, there is a `StalkComparison P D`.

## The statements in the setting of the λ-adic comparison

Each of the following statements asserts its predicate in every setting of
`CoherentComparisonStatement`, with the same binders and the same two
instances on the characteristic of \(\Omega\):

* `CanonicalPullbackIsIsoStatement`
* `CanonicalPullbackCoherentStatement`
* `CanonicalCohomologyComparisonStatement`
* `CanonicalStalkComparisonStatement`

In such a setting \(\Omega\) is an algebraic closure of a finite field \(k\)
and \(\mathcal O\) is a complete discrete valuation ring of characteristic
zero with finite residue field of characteristic \(\ell\ne\operatorname{char}k\).
\(K\) is its fraction field.

`CoherentComparisonReductionStatement` says that these four statements
together imply `CoherentComparisonStatement`. The universe parameters `wX`,
`wY` and `wR` of the derived categories in the compatibility fields are the
same in `CanonicalCohomologyComparisonStatement` and in the target.

## Mathematical origin

The inputs split `CoherentComparison` along the structure of the λ-adic
formalism. In Deligne's *Rapport sur la formule des traces*, SGA 4½, §2
(`deligne-1977-sga4-half-cohomologie-etale`; Definition 2.1, printed p. 82,
and 2.9–2.11, printed pp. 84–85), a λ-adic sheaf is a projective system of
finite levels. Its inverse image is taken level by level, and its cohomology
is the limit of the cohomology of the levels, tensored with the fraction field.

Bhatt and Scholze, *The pro-étale topology for schemes*, §6.8
(`bhatt-scholze-2015-proetale-topology`, PDF pp. 58–60), realize such a
system on the pro-étale site. Definition 6.8.3 calls a sheaf of
\(\mathcal O_E\)-modules lisse if it is locally free of finite rank.
Proposition 6.8.4(1) (PDF p. 59) identifies lisse \(\mathcal O_E\)-sheaves
with compatible systems of lisse \(\mathcal O_E/\varpi^n\)-sheaves.

* `CanonicalPullbackIsIso` says that pullback commutes with this passage to
  the limit for lisse systems. The expected reason is that pro-étale locally
  the levels are constant, so the limit is locally free of finite rank.
* `CanonicalPullbackCoherent` asks that these canonical comparisons be
  compatible with identities and composition, as the term-by-term inverse
  image of λ-adic sheaves is.
* `CanonicalCohomologyComparison` and `CanonicalStalkComparison` are the
  comparisons of the λ-adic cohomology and of the geometric stalks with the
  pro-étale realization. They come with their compatibilities with pullback,
  endomorphisms and traces, and the pullbacks are the canonical ones.
