# Topology of the n-fold cover of a split torus over a nonarchimedean local field

The module `Langlands.Covering.BrylinskiDeligne.LocalTorusCoverTopology`
makes the covering torus `LocalTorusCover.Cover hζ hT D` of the module
`Langlands.Covering.BrylinskiDeligne.LocalTorusCover` a topological central
extension of `T(F)` by the finite discrete group `μₙ(F)`: a locally compact,
Hausdorff, totally disconnected topological group whose projection to `T(F)`
is a covering map. This is the torus case of Construction 10.3 of Brylinski and
Deligne and of the exact sequence of locally compact groups in §3.1 of Gan and
Gao, for the cover defined by the norm-residue symbol of degree `n` and with
the topology obtained by the direct argument described under Route (see also
Sources).

The module has two parts. The first, in the namespace
`Langlands.GroupScheme.TorusSymbol`, is about the tensor symbol of the module
`Langlands.GroupScheme.Torus.TensorSymbol` for an arbitrary coefficient group
of finite exponent. The second, in the namespace
`Langlands.Covering.BrylinskiDeligne.LocalTorusCover`, applies it to the cover
defined by the Hilbert symbol.

## Setting and topologies

- `F : Type u` is a nonarchimedean local field (`IsNonarchimedeanLocalField F`
  with `ValuativeRel F` and `TopologicalSpace F`); `n : ℕ` is positive
  (`[NeZero n]`) and `hζ : (primitiveRoots n F).Nonempty`.
- `T` is a `CommGroupScheme` over `Spec F` with `hT : IsSplitTorus T.toGrp`,
  `Y = cocharacterLattice T`, `Q` is a quadratic form on `Y` and
  `D : Bisector Q`.
- `T(F)` is `rationalPoints T.toGrp`, with the topology
  `rationalPointTopology F T.toGrp.X` of the module
  `Langlands.AlgebraicGeometry.PointTopology.RationalPoints`: the topology of
  the `F`-points of an affine scheme over the topological field `F`. Its
  definition asks for the instance `IsAffine T.toGrp.X.left`, which holds for
  every split torus by `TorusSymbol.isAffine_left hT`; the statements that use
  this topology take it as an instance argument. Since this topology is not a global instance, the
  statements that use it have the form
  `letI : TopologicalSpace (rationalPoints T.toGrp) :=
  rationalPointTopology F T.toGrp.X; P`.
- `μₙ(F) = rootsOfUnity n F` has the subspace topology of `Fˣ`.
- The cover, a `NormalizedTwoCocycle.Extension`, carries the
  `TopologicalSpace` instance that the module
  `Langlands.GroupTheory.CocycleExtension` puts on every such extension: the
  product topology of `μₙ(F) × T(F)` transported through the coordinates
  `(ζ, x)` of the extension (`NormalizedTwoCocycle.Extension.equivProd`,
  `NormalizedTwoCocycle.Extension.homeomorphProd`). No new topology is
  defined in this module.

## The tensor symbol (namespace `Langlands.GroupScheme.TorusSymbol`)

Here `F` is any field, `A` a commutative group, `h : Fˣ →* Fˣ →* A`,
`D : Y →ₗ[ℤ] Y →ₗ[ℤ] ℤ`, and `symbol hT D h` is the tensor symbol
`T(F) × T(F) → A`.

- `powerSubgroup T e` is the subgroup of `e`-th powers in `T(F)`, the range of
  `powMonoidHom e`; `mem_powerSubgroup` says `t ∈ powerSubgroup T e ↔ ∃ s,
  s ^ e = t`.
- `isAffine_left`: the scheme underlying a split torus over a field is affine.
- `symbol_pow_left`, `symbol_pow_right`: the symbol of a `k`-th power is the
  `k`-th power of the symbol, in either argument.
- `symbol_eq_one_of_mem_powerSubgroup_left`,
  `symbol_eq_one_of_mem_powerSubgroup_right`: if `a ^ e = 1` for every
  `a : A`, the symbol is `1` as soon as one argument is an `e`-th power.
- `symbol_mul_mem_powerSubgroup`: under the same hypothesis,
  `symbol (x u) (z w) = symbol x z` for `u`, `w` in `powerSubgroup T e`.
- `isLocallyConstant_symbol`: for any topology on `T(F)` with continuous
  multiplication in which `powerSubgroup T e` is open, and `A` of exponent
  dividing `e`, the map `(x, z) ↦ symbol x z` is locally constant on
  `T(F) × T(F)`; indeed it is constant on each product of cosets
  `x U × z U` of `U = powerSubgroup T e`.
- `continuousSMul_coefficientAction`: the trivial action
  `TorusSymbol.coefficientAction` is continuous for any topologies.
- `continuous_normalizedCocycle`: under the hypotheses of
  `isLocallyConstant_symbol` and for any topology on `A`, the normalized
  two-cocycle `normalizedCocycle hT D h` is continuous.
- `isTopologicalGroup_extension`: if moreover `T(F)` and `A` are topological
  groups, the extension `Extension hT D h` with the product topology is a
  topological group. This is `NormalizedTwoCocycle.Extension.topologicalGroup`
  applied to the continuous cocycle.
- `isOpen_powerSubgroup`: over a nonarchimedean local field, with
  `[IsAffine T.toGrp.X.left]`, if `(e : F) ≠ 0` then `powerSubgroup T e` is
  open in `T(F)` for `rationalPointTopology F T.toGrp.X`.

### Proof of `isOpen_powerSubgroup`

A private lemma chooses coordinates: a basis `b` of `Y` indexed by a finite
type `I` and rational characters `χ i` with `χ i (y(a)) = a ^ (b.repr y i)`.
They come from `IsSplitTorus.exists_cocharacterCoordinates`, the perfectness
of `latticePairing T` (`IsSplitTorus.isPerfPair_latticePairing`) and
`CocharacterUniformizer.rationalCharacterEval_cocharacterPoints`. A second
private lemma shows `t = ∏ i, b i (χ i t)` for every `t ∈ T(F)`: both sides are
homomorphisms of `t` that agree on the points `y(a)`, which generate `T(F)`
(`closure_cocharacterPoint_eq_top`). Let `W` be the set of `t` such that every
`χ i t` is an `e`-th power in `Fˣ`. It is open, as a finite intersection of
preimages of the open subgroup of `e`-th powers of `Fˣ`
(`GaloisCohomology.Local.isOpen_range_powMonoidHom`, which needs
`(e : F) ≠ 0`) under the continuous maps `χ i`
(`continuous_rationalCharacterEval`). It contains `1`, and it lies in
`powerSubgroup T e`: if `χ i t = c i ^ e`, then
`t = (∏ i, b i (c i)) ^ e`. A subgroup that is a neighbourhood of `1` is open
(`Subgroup.isOpen_of_mem_nhds`).

## The cover (namespace `Langlands.Covering.BrylinskiDeligne.LocalTorusCover`)

Here the coefficients are `μₙ(F)`, `h = hilbertPairing hζ`, and the cover is
`Cover hζ hT D` with its `GroupExtension` `groupExtension hζ hT D` and
distinguished section `sectionMap hζ hT D`. A private lemma derives
`(n : F) ≠ 0` from `hζ`, and another proves that `μₙ(F)` has exponent dividing
`n`.

- `discreteTopology_rootsOfUnity`: `μₙ(F)` is discrete. It is a finite subset
  of the Hausdorff space `Fˣ`.
- `powerSplitting : powerSubgroup T n →* Cover hζ hT D`: the distinguished
  section restricted to the `n`-th powers is a homomorphism, so the cover splits
  over `T(F)ⁿ`; `powerSplitting_apply` and `rightHom_powerSplitting` say that it
  is `x ↦ sectionMap hζ hT D x` and lies over the inclusion. Since
  `s(x) s(z) = symbol(x, z) · s(xz)` (`TorusSymbol.sectionMap_mul`) and the
  symbol is trivial when `x` is an `n`-th power, this is immediate.
- `isOpen_powerSubgroup`: `powerSubgroup T n` is open in `T(F)`.
- `continuous_cocycle`: the cocycle of the cover is continuous; it is even
  locally constant by `TorusSymbol.isLocallyConstant_symbol`.
- `isTopologicalGroup`: the cover is a topological group.
- `continuous_inl`, `continuous_rightHom`, `continuous_sectionMap`: the
  inclusion of `μₙ(F)`, the projection to `T(F)` and the distinguished section
  are continuous.
- `isHomeomorphicTrivialFiberBundle`: the projection is homeomorphic, over
  `T(F)`, to the first projection `T(F) × μₙ(F) → T(F)`.
- `isCoveringMap_rightHom`: the projection is a covering map. A private lemma
  shows that a map homeomorphic over its base to the projection of a product
  with a discrete fibre is a covering map.
- `isLocalHomeomorph_rightHom`: the projection is a local homeomorphism.
- `t2Space`, `locallyCompactSpace`, `totallyDisconnectedSpace`: the cover is
  Hausdorff, locally compact and totally disconnected. Each follows from the
  homeomorphism with `μₙ(F) × T(F)` and the same property of `T(F)`
  (`rationalPoint_t2Space`, `rationalPoint_locallyCompactSpace`,
  `rationalPoint_totallyDisconnectedSpace_of_localField`) and of the discrete
  group `μₙ(F)`. Local compactness of `T(F)` uses the smoothness of a split
  torus (`IsSplitTorus.smooth`).
- `continuous_powerSplitting`: the splitting over the `n`-th powers is
  continuous.

## Route

Brylinski and Deligne obtain the topology on the extension of `G(F)` from
Lemma 10.2, which says that evaluating a section of `K₂` on the `F`-points of a
scheme gives a locally constant map to `K₂^cont(F)`; they prove it with
Galois cohomology. For a split torus the cover is given by an explicit cocycle,
and this module proves its local constancy directly, by the argument of the
first part: the cocycle takes values in a group of exponent `n`, it is
bimultiplicative, and the `n`-th powers form an open subgroup of `T(F)`. The
module does not compare its topology with the one obtained from Lemma 10.2.
The splitting over `T(F)ⁿ` is derived here from the same bimultiplicativity;
it is not a statement of either source.

## Scope

- Only split tori are treated. The module does not topologize the covers of
  `G(F)` for a general split reductive group `G`.
- Archimedean fields are not treated: `F` is a nonarchimedean local field.

## Sources

J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by K₂*,
Publ. Math. IHÉS 94 (2001), source `brylinski-deligne-2001-central-extensions`,
printed p. 69:

- Lemma 10.2: for a scheme `X` of finite type over a local field `F` and a
  section `s` of `K₂` over `X`, the map `X(F) → K₂^cont(F)` obtained by
  evaluating `s` is locally constant;
- Construction 10.3: pushing the extension of `G(F)` by `K₂(F)` out along
  `K₂(F) → K₂^cont(F)` gives a topological central extension of the locally
  compact group `G(F)` by the finite discrete group `K₂^cont(F)`.

W. T. Gan and F. Gao, *The Langlands–Weissman program for Brylinski–Deligne
extensions*, Astérisque 398 (2018), source
`gan-gao-2018-langlands-weissman-program`:

- §3.1, printed p. 204: pushing out along the `n`-th Hilbert symbol gives a
  short exact sequence `1 → μₙ(F) → G̃ → G → 1` of locally compact topological
  groups;
- §3.3, printed p. 205: the covering torus is the pull-back of this sequence
  to `T(F)`, described by the bisector `D`.

Gan and Gao use as their `n`-th symbol a power of the Hilbert symbol of order
`#μ(F)`; the cover here is defined with the norm-residue symbol of degree `n`
(see the Normalization section of `LocalTorusCover.md`).
