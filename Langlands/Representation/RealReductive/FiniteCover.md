# Finite central coverings

Module `Langlands.Representation.RealReductive.FiniteCover`, namespace
`Langlands.RealReductive`. It defines the class of coverings used for real reductive groups
that are not linear, and shows that the identity is one.

## Definition

For topological groups `Gcov` and `G` and a group homomorphism `p : Gcov →* G`,
`IsFiniteCentralCover p` is the `Prop`-valued structure with four fields:

- `surjective`: `p` is onto;
- `isLocalHomeomorph`: `p` is a local homeomorphism (Mathlib's `IsLocalHomeomorph`; in
  particular `p` is continuous and open);
- `finite_ker`: the kernel `p.ker` is a finite set;
- `ker_le_center`: the kernel lies in the centre `Subgroup.center Gcov`.

The structure assumes nothing about `Gcov` or `G` beyond the group and topology
instances. In the modules that use it, `G` is the linear group of a
`RealReductiveGroup 𝔸 G` (module `Langlands.Representation.RealReductive.Basic`) and `Gcov`
is a topological group.

## Theorem

`isFiniteCentralCover_id G : IsFiniteCentralCover (MonoidHom.id G)`. The identity is
surjective, a homeomorphism (`Homeomorph.refl`), and its kernel is `⊥`, which is the finite
set `{1}` and lies in the centre. Linear real reductive groups are this trivial-cover case.

## Source and comparison

Wallach, *Real Reductive Groups I* (1988), §2.1.1, printed p. 42: for a symmetric subgroup
`G_ℂ` of `GL(n, ℂ)` with real points `G_ℝ`, "By a *real reductive group* we will mean a
finite covering, `G`, of an open subgroup `G₀` of `G_ℝ`", with `p` the covering
homomorphism from `G` onto `G₀`. For a `RealReductiveGroup 𝔸 G` (module
`Langlands.Representation.RealReductive.Basic`) the open subgroup `G₀` is the image of
`toUnits`, and `p` here maps onto `G`.

A covering homomorphism of topological groups is a local homeomorphism with discrete
kernel; "finite covering" makes the kernel finite. The structure also asks the kernel to be
central. A discrete normal subgroup of a connected topological group is central, so for
connected `Gcov` this is automatic; Wallach's groups need not be connected, and the
structure keeps centrality as an explicit field, matching the central extensions that
metaplectic covers are. For example, the Kazhdan–Patterson local cover at a real place is a
central extension by a finite group of roots of unity, and the module
`Langlands.Representation.RealReductive.Instances.IntertwiningKazhdanPatterson` proves
`isFiniteCentralCover_kpRealPlaceProjection` for it.
