# Root subgroups of a simply connected group and of its almost-simple factors

The module `Langlands.GroupScheme.SimplyConnected.FactorRootPointComparison` compares the root
subgroups, the points normalizing the maximal torus, and the coroots of a group with those of
one of its almost-simple factors.

## Setting

`G` is a group scheme over a field `k` and `D : SimplyConnectedAlmostSimpleProduct G` is an
isomorphism of `G` with a finite product of simply connected almost-simple factors, with
projections `D.projection i` and inclusions `D.inclusion i`. The torus `t : T ⟶ G` is a
maximal torus, and `F : D.FactorMaximalTorus t i` is a compatible maximal torus of the factor
`i`. It has a torus `F.torus` with an embedding `F.subgroupHom` into the factor, a map
`F.torusHom : F.torus ⟶ T` and a split projection `F.projection` back to it, written
`F.projectionHom : T ⟶ F.torus` as a morphism of commutative group schemes. A character `β` of
`F.torus` pulls back to the character `F.projectionHom ≫ β` of `T`, and a character `α` of `T`
restricts to the character `F.torusHom ≫ α` of `F.torus`. For a split pinning `p` of `G`, a root
datum `Q` of the factor torus (`hQ : IsRootDatumOf F.subgroupHom Q`) defines the induced pinning
`F.inducedPinning D hG p hQ` of the factor. `F.rootIndex` sends a root of the factor to the
ambient root with the pulled-back character.

## Root subgroups

- `torusHom_comp_projection`: the factor torus maps to the factor through `T` and the
  projection.
- `projection_mem_subgroup`: if `α = F.projectionHom ≫ β`, then the projection to the factor
  carries points of the root subgroup `RelativeRoot.subgroup t α` into
  `RelativeRoot.subgroup F.subgroupHom β`. A homomorphism carries a root subgroup into the root
  subgroup of the image torus (`RelativeRoot.comp_mem_subgroup`). Restricting the torus along
  `F.torusHom` keeps the points in the root subgroup of the restricted character
  (`RelativeRoot.subgroup_le_subgroup_comp_torusHom`). The restriction of
  `F.projectionHom ≫ β` along `F.torusHom` is `β`.
- `inclusion_mem_subgroup`: the converse direction. The inclusion of the factor carries
  `RelativeRoot.subgroup F.subgroupHom β` into `RelativeRoot.subgroup t (F.projectionHom ≫ β)`.
  The torus `T` is the sum of the image of `F.torusHom` and the complement
  `𝟙 - F.projectionHom ≫ F.torusHom`. The complement projects trivially to the factor
  (`complement_projectionHom`), so it commutes with the factor. The general decomposition
  criterion `RelativeRoot.mem_subgroup_of_decomposition` then applies.

## Points normalizing the torus

For an automorphism `σ` of `T`, `normalizerEnd σ` restricts it along `F.torusHom` and projects
back to `F.torus`. If a rational point `n` of `G` normalizes `T` through `σ`, then conjugation
by its projection to the factor acts on the factor torus by `normalizerEnd σ`
(`subgroupHom_comp_innerIso`). When `F.subgroupHom` is a monomorphism, the endomorphisms for
`σ` and `σ⁻¹` are mutually inverse (`normalizerEnd_comp_normalizerEnd`), which gives the
automorphism `normalizerAut`. Hence `projection_mem_normalizerPoints`: the projection carries
`normalizerPoints t` into `normalizerPoints F.subgroupHom`.

## Root maps

Let `x : p.RootParametrization (F.rootIndex … b)` be a root map of the pinning of `G` for the
ambient root of a factor root `b`.

- `root_subgroup_le_range_inclusion`: the ambient root subgroup lies in the factor, since the
  root is assigned to the factor `i` (`rootFactorIndex_eq_iff`).
- `factorRootHom`: `x.hom` factors through the inclusion of the factor, which represents its
  range (`inclusion_isRepresentedBy`). By `factorRootHom_comp` and `factorRootHom_eq`, the
  factored map is `x.hom` followed by the projection.
- `factorRootParametrization`: the factored map is a root map of the induced pinning at `b`. It
  is a monomorphism with closed image because its composite with the closed inclusion is `x.hom`.
  Its range is the root subgroup of `Q.root b` by `projection_mem_subgroup` and
  `inclusion_mem_subgroup`, since the ambient root is `F.projectionHom ≫ Q.root b`
  (`rootIndex_root`). Torus equivariance follows from that of `x`, restricted along
  `F.torusHom`, with `F.torusHom ≫ p.rootDatum.root (F.rootIndex … b) = Q.root b`
  (`rootIndex_restrict`).
- `projection_rationalPoint`: the projection of `x.rationalPoint c` is the rational point of
  `factorRootParametrization x` at `c`.
- `exists_projection_rationalPoint`: for every root map `y` of the induced pinning at `b`, the
  projection of `x.rationalPoint c` is `y.rationalPoint (c * e)`. The scalar `e` is the nonzero
  `RootParametrization.comparisonScalar` of the two root maps of the factor and does not depend
  on `c` (`RootParametrization.rationalPoint_eq_comparisonScalar`).

## Coroots

- `pairing_coroot_comp_torusHom`: every ambient root `β` pairs with `Q.coroot b ≫ F.torusHom` as
  with the ambient coroot of `F.rootIndex … b`. If `β` belongs to the factor `i`, it is
  `F.rootIndex … c` for some factor root `c` (`rootIndex_surjective`). Its restriction to the
  factor torus is `Q.root c`, and the pairings of the factor root datum are those of the ambient
  one (`pairing_rootIndex`). If `β` belongs to another factor, its restriction to the factor
  torus vanishes (`root_restrict_eq_zero_of_other`), and so does its pairing with the coroot of a
  root of the factor `i` (`pairing_eq_zero_of_rootDatumFactorIndex_ne`).
- `coroot_comp_torusHom`: if `G` is simply connected, then
  `Q.coroot b ≫ F.torusHom = p.rootDatum.coroot (F.rootIndex … b)`. The difference `m` pairs
  to zero with every root, so it lies in the kernel of the coroot form. For a simply connected
  group the coroots span the cocharacter lattice (`splitSimplyConnectedCorootSpan`). Mathlib's
  `RootPairing.disjoint_corootSpan_ker_corootForm` says that the coroot span meets the kernel of
  the coroot form only in `0`, so `m = 0`.

## Other factors

`projection_rationalPoint_eq_one`: if the root `a` belongs to a factor other than `i`, then the
projection to the factor `i` kills every rational point of every root map of `a`. The root
subgroup of `a` lies in the image of the factor of `a` (`root_subgroup_le_rootFactorIndex`), and
the projection to `i` kills the points of every other factor
(`inclusion_projection_points_ne`).

## Source

The comparison is internal to the Library's construction of the factor decomposition and has no
separate statement in the sources. It uses two classical facts, both available as Library
results. A simply connected semisimple group is the product of its simply connected
almost-simple factors (`IsSimplyConnected.almostSimpleProduct`, module
`Langlands.GroupScheme.SimplyConnected.AlmostSimpleProduct`; structural background in Conrad,
Gabber and Prasad, *Pseudo-reductive groups*, second edition (2015), Proposition A.5.14, printed
pp. 519–520, PDF pp. 545–546, registered as `conrad-gabber-prasad-2015-pseudo-reductive`), and
the root systems of the factors are the irreducible components. The coroots of a simply connected
split group span its cocharacter lattice (`splitSimplyConnectedCorootSpan`, module
`Langlands.GroupScheme.SimplyConnected.SplitNecessity`).
