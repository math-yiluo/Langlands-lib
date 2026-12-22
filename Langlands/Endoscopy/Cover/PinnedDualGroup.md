# Pinned complex dual groups realized in a matrix L-group

This module connects actual pinned complex reductive groups with the matrix data of
`Endoscopy.Cover`. A matrix L-group `L : Generic.MatrixLGroup W` gives only a subgroup
`L.group ⊆ GL_n(ℂ) × W` and its fibre `L.dual` over `1`. The predicate
`Cover.IsPinnedRealization P b q L j x s` asks for a torus embedding `j`, simple root
homomorphisms `x` and a section `s` with the properties of a Γ-splitting. A connected matrix
group alone need not carry a pinning, so this module starts from a pinned group scheme and
derives `j` and `x` from it.

## Source

Langlands–Shelstad, *On the definition of transfer factors*, Math. Ann. 278 (1987), §2.6,
pp. 18–19 of the retained PDF (`langlands-shelstad-1987-definition-transfer-factors`). There
one fixes a Γ-splitting `(B̂, T̂, {X_{α^∨}})` of `Ĝ`, with `Γ` acting on `Ĝ` by automorphisms
that preserve it. For a maximal torus `T` of `G`, split over the field `K`, the action of
`σ ∈ Γ` on `T`, transported to `T̂`, is written `σ_T = ω_T(σ) ⋊ σ` with `ω_T(σ)` in the Weyl
group `Ω(Ĝ, T̂)`. In this module, `Γ` is replaced by a topological group `W` with a continuous
homomorphism `q : W → Gal(K/F)`, and the dual torus `T̂` is identified with
`Hom(Y, ℂ^×)` for `Y = X_*(T_K)`.

## The structure `PinnedDualGroup P b L`

Fix a root pairing `P : SplitPairing F K T I` of a torus `T` split over `K`, with a base `b`,
and a matrix L-group `L`. A term `D : PinnedDualGroup P b L` consists of:

* `group`: an affine group scheme over `ℂ` (the dual group `Ĝ`), with a split pinning
  `pinning : SplitPinning group`. This gives the split maximal torus `T̂ = pinning.torus` with
  its `inclusion`, the root datum `pinning.rootDatum`, the base `pinning.base`, and the simple
  root vectors `pinning.pinning`. `SplitPinning` contains `IsConnectedReductive group`.
* `rep : MatrixRepresentation group (Fin L.n)`, a closed immersion (`isClosedSubgroup`) whose
  image on complex points is `L.dual` (`dual_eq`).
* `datum : RootPairing.Equiv pinning.rootDatum P.flip`, an isomorphism of root data from
  `(X^*(T̂), X_*(T̂))` onto the dual `(Y, X)` of `P`. It carries the roots of `T̂` to the coroots
  of `P` and the coroots of `T̂` to the roots of `P`. `mem_base_iff` says that it carries the
  simple roots of the pinning exactly to the simple coroots of `b`.
* `torusPoint : SplitDual F K T →* T̂(ℂ)`, with `characterValues_torusPoint`: the character
  `χ` of `T̂` takes the value `t(datum χ)` at `torusPoint t`. Characters separate the points
  of a split torus, so this property determines `torusPoint`. The field records the
  identification `T̂(ℂ) = Hom(X^*(T̂), ℂ^×) ≅ Hom(Y, ℂ^×)`.

The same structure serves an ambient group and an endoscopic group: for an endoscopic datum
one takes the root pairing, base and matrix L-group of the endoscopic group.

## Derived matrix data

* `PinnedDualGroup.matrix` is the matrix of a complex point, `rep.rationalMatrix`.
* `PinnedDualGroup.torusEmbedding` is `j = matrix ∘ inclusion ∘ torusPoint`.
* `PinnedDualGroup.simpleRootPoint a` is the map `c ↦ x_a(c)` on complex points, where `x_a`
  is the normalized root parametrization `pinning.normalizedSimpleRootParametrizations a`.
  This is the root homomorphism of the simple root `a` whose differential is the pinned root
  vector.
* `PinnedDualGroup.rootEmbedding i` is `x_i = matrix ∘ simpleRootPoint (datum⁻¹ i)` when the
  coroot `i` of `P` is simple, and the trivial homomorphism otherwise.

## Proved properties

* `matrix_mem_group`: matrices of complex points of `group` lie in `L.group` over `1`.
* `matrix_injective`, `inclusion_map_injective`, `torusPoint_injective` and
  `torusEmbedding_injective`. These follow from the closed immersions `rep` and `inclusion`
  (`rationalMatrix_injective` and cancellation of monomorphisms) and from the separation of
  points of `Hom(Y, ℂ^×)` by `Y`, through the bijection `datum.weightMap`.
* `mem_pinning_base`, `rootEmbedding_of_mem`, and `rootEmbedding_injective` (from
  `rationalPoint_injective` of root parametrizations).
* `charValue_torusPoint`: the root `datum⁻¹ i` of `T̂` takes the value `t(P.coroot i)` at
  `torusPoint t`.
* `isDualRootHom`: for a simple coroot `i`, `x_i` is a root homomorphism of the coroot
  `P.coroot i` for `j`, in the sense of `TransferFactor.IsDualRootHom`. The proof applies the
  torus equivariance of the normalized root parametrization at the point `torusPoint t` and
  evaluates the root by `charValue_torusPoint`.

## Pinned Weil sections

`IsPinnedWeilSection P b L q D s` says that `s : W → GL_n(ℂ)` is a locally constant
homomorphism with `(s(w), w) ∈ L.group`. It also says that for each `w`, conjugation by `s(w)`
on `L.dual` is the matrix form of an automorphism `θ : D.pinning.Iso D.pinning` of the pinned
group, and that there is an element `ω` of the Weyl group of `P` such that

  `datum(θ_T^* χ) = q(w)^{-1} · (ω^{-1})^∨ (datum χ)` for every character `χ` of `T̂`,

where `θ_T^* χ = (characterLattice.congr θ.torusIso).symm χ` is `χ ∘ θ_T`. On `Hom(Y, ℂ^×)`
this is the transport `σ_T = ω_T(σ) ⋊ σ` of LS §2.6, in the conventions of
`IsPinnedRealization.stable`: there `dualAct (torusAction F K T) (q w) t` is
`t ∘ q(w)^{-1}`, and `weylOnDual P ω t` is `t ∘ ω^∨`.

## Separately stated inputs

Each input is a `Prop`-valued definition quantified over all data. This file states them and
does not prove them.

* `PinnedDualGroup.CentralizerStatement`: a point of `L.dual` that centralizes `j` lies in the
  image of `j`. Mathematically, in a connected reductive group the centralizer of a maximal
  torus is the torus, and `torusPoint` is onto `T̂(ℂ)` because `datum` identifies the
  character lattices.
* `PinnedDualGroup.RootsStatement`: for `y ≠ 0` in `Y`, some nontrivial homomorphism
  `u : ℂ → GL_n(ℂ)` with values in `L.dual` satisfies `TransferFactor.IsDualRootHom` for
  `(j, y)` exactly when `y` is a coroot of `P`. The homomorphisms `u` here are arbitrary
  group homomorphisms, with no continuity or algebraicity assumed. Mathematically, the
  equivariance makes every `u(c)` conjugate to all its positive powers, so `u(c)` is
  unipotent. Its logarithm is additive in `c` and lies in the sum of the weight spaces of
  `Lie(Ĝ)` whose weights are integral multiples `k y`. On such a component, the dependence
  on `c` is through a map `ℂ → ℂ` that is additive, multiplicative and equal to `z ↦ z^k` on
  `ℂ^×`. This forces `k = 1`, so `y` is a root of `T̂`, that is, a coroot of `P`.
* `PinnedDualGroup.SimpleTitsExistsStatement`: for every simple coroot `i` there is a dual
  Tits element `x_i(1) u(-1) x_i(1)` in the sense of `TransferFactor.IsDualSimpleTitsElement`.
  For `SL_2` this is `[[1,1],[0,1]] [[1,0],[-1,1]] [[1,1],[0,1]] = [[0,1],[-1,0]]`.
* `PinnedDualGroup.SimpleTitsUniqueStatement`: this element is unique, again among all
  negative root homomorphisms `u` allowed by `IsDualSimpleTitsElement`. Such a `u` has the
  form `c ↦ u_0(κ c)` for the root homomorphism `u_0` of the negative root. In the
  rank-one image, `x(1) u_0(-κ) x(1) = [[1-κ, 2-κ], [-κ, 1-κ]]` normalizes the torus only for
  `κ = 1`.
* `PinnedDualGroup.BraidStatement`: dual Tits elements of the simple coroots satisfy the braid
  relations. These are the matrix images of the braid relations of the Tits representatives
  of the pinning (`Langlands.GroupScheme.titsBraid`).
* `PinnedDualGroup.ContinuityStatement`: `j` is continuous on `AnalyticDual`, which carries the
  evaluation topology. The matrix entries of `j(t)` and of `j(t)^{-1}` are finite linear
  combinations of the values `t(y)`, since `rep ∘ inclusion` is a morphism from the split torus
  `T̂`.
* `PinnedDualGroup.WeilSectionStatement`: a pinned Weil section permutes the simple root
  homomorphisms and acts on `j` by `t ↦ weylOnDual P ω^{-1} (dualAct (q w) t)`. The torus part
  is the lattice formula of `IsPinnedWeilSection`, read through `characterValues_torusPoint`.
  The root part holds because the pinned automorphism `θ` carries the normalized root
  parametrization of each simple root to that of its image, which has the same pinned root
  vector.

## Assembly

`PinnedDualGroup.isPinnedRealization` proves, from these seven statements, that
`IsPinnedRealization P b q L D.torusEmbedding D.rootEmbedding s` holds for every pinned dual
group `D` and every pinned Weil section `s`. In `TransferFactor.IsDualSplitting`, the fields
`torus_mem`, `injective`, `root_hom` and `root_injective` come from the proved properties
above, `centralizer_le` from `CentralizerStatement`, and `roots_eq` from `RootsStatement`.
The fields `section_mem` and `section_mul`, and the field `locallyConstant` of
`IsPinnedRealization`, come from `IsPinnedWeilSection`. The fields `section_torus`,
`section_root` and `stable` come from `WeilSectionStatement`, and `continuous` comes from
`ContinuityStatement`. Existence together with uniqueness gives the first part of
`HasSimpleTitsLifts`, and `BraidStatement` gives its second part.
