# Cover topologies for push-outs along a Steinberg symbol; covers of `G(ℝ)` and `G(ℂ)`

The module `Langlands.Covering.BrylinskiDeligne.ArchimedeanSplitCover` defines the cover
topologies on the push-out of the cover of a split reductive group `G(F)` by `K₂(F)` along a
Steinberg symbol with values in a discrete group, proves that such a topology is Hausdorff and
locally compact when `F` is, and states that for `F = ℝ` or `ℂ` and a continuous symbol with
values in a finite discrete group there is exactly one cover topology. The declarations are in
the namespace `Langlands.Covering.BrylinskiDeligne.ArchimedeanSplitCover`. The module states
this last proposition and does not prove it.

## Setting

`F` is a field with a topology, `A` a commutative group with the discrete topology and
`s : SteinbergSymbol F A` a Steinberg symbol: a map `Fˣ → Fˣ → A`, multiplicative in each
argument, with `s a b = 1` when `a + b = 1` (module `Langlands.KTheory.MilnorK2`).
`S : SteinbergTorusCover q M δ E` is a central extension of `G(F)` by `K₂(F)` presented by the
full Steinberg group of the simply connected derived cover and the bisector cover of the split
torus (module `Langlands.Covering.BrylinskiDeligne.SplitK2Cover`).

The module `Langlands.Covering.BrylinskiDeligne.SplitK2CoverPushout` provides, for every field
and every Steinberg symbol:

- the push-out `SplitK2CoverPushout.Cover S s` of `S` along `K₂(F) → A`, the map induced by `s`;
- the central extension `SplitK2CoverPushout.extension S s` of `G(F)` by `A`, with inclusion
  `inl` of `A` and projection `rightHom` to `G(F)`;
- the root lifts `SplitK2CoverPushout.rootLift S s α t`, lying over the root points `x_α(t)`;
- the injective homomorphism `SplitK2CoverPushout.torusLift S s` from the cover of `T(F)` by `A`
  with cocycle `s(a, b)^{D(y, z)}` (`D` the bisector of `δ`), lying over `T(F) → G(F)`.

The rational points `G(F)` and `T(F)` carry the topologies of rational points of affine schemes
over `F`, `LocalSplitCover.pointTopology G` and `LocalSplitCover.torusPointTopology p` (module
`Langlands.Covering.BrylinskiDeligne.LocalSplitCover`). The cover of `T(F)` carries the product
topology of `A × T(F)` in its coordinates (`NormalizedTwoCocycle.Extension.instTopologicalSpace`,
module `Langlands.GroupTheory.CocycleExtension`).

## Cover topologies

`IsCoverTopology s S` is a structure on a topology `τ` on `SplitK2CoverPushout.Cover S s`, with
four fields:

1. `isTopologicalGroup`: the push-out is a topological group;
2. `isLocalHomeomorph_rightHom`: the projection to `G(F)`, with `pointTopology G`, is a local
   homeomorphism;
3. `continuous_rootLift α`: for each root `α`, the root lift `t ↦ x̃_α(t)` is continuous on `F`;
4. `continuous_torusLift`: the map from the cover of `T(F)`, with the product topology, is
   continuous.

These are the four fields of `LocalSplitCover.IsCoverTopology` (module
`Langlands.Covering.BrylinskiDeligne.LocalSplitCover`), which is defined for the push-out along the
`n`-th Hilbert symbol of a nonarchimedean local field; here the field is any field with a topology
and the symbol any Steinberg symbol with values in a discrete group.

## Proved consequences

- `continuous_inl`: the inclusion of `A` in the push-out is continuous for every topology on the
  push-out, because `A` is discrete.
- `IsCoverTopology.continuous_rightHom`, `IsCoverTopology.isOpenMap_rightHom`: the projection of a
  cover topology to `G(F)` is continuous and open, as every local homeomorphism is.
- `IsCoverTopology.t2Space`: if `F` is Hausdorff, a cover topology is Hausdorff. A topological
  group is Hausdorff once `1` can be separated from every `x ≠ 1`. If `x` lies over `1`, it lies
  outside the domain of a local inverse of the projection at `1`, because a local homeomorphism is
  injective on that domain. Otherwise the preimage of the complement of the image of `x`
  separates them, since `G(F)` is Hausdorff (`rationalPoint_t2Space`).
- `IsCoverTopology.locallyCompactSpace`: if `F` is a Hausdorff, locally compact topological ring,
  a cover topology is locally compact. `G(F)` is locally compact
  (`rationalPoint_locallyCompactSpace`, using that `G` is smooth, hence locally of finite type).
  So the open image of a local homeomorphism at `1` contains a compact neighbourhood of the
  identity of `G(F)`. Its image under the local inverse is a compact neighbourhood of `1` in the
  push-out, and a topological group with a compact neighbourhood of `1` is locally compact.

Neither `t2Space` nor `locallyCompactSpace` uses that `A` is discrete.

## The statement

`ArchimedeanCoverTopologyStatement.{u, v, w}` is the following proposition. Let

- `F : Type u` be a field with `RCLike F`, with its norm topology; such a field is isomorphic as
  a normed field to `ℝ` or to `ℂ`;
- `A : Type w` be a finite commutative group with the discrete topology;
- `s : SteinbergSymbol F A` be a Steinberg symbol such that `(a, b) ↦ s a b` is continuous on
  `Fˣ × Fˣ`;
- `S : SteinbergTorusCover q M δ E` be a cover of `G(F)` by `K₂(F)`, with `E : Type v`, for
  arbitrary split data `G`, `p`, `d`, `π`, `h`, `q`, `CD`, `M`, quadratic form `Q` and bisector
  datum `δ`.

Then there is exactly one topology `τ` on `SplitK2CoverPushout.Cover S s` with
`IsCoverTopology s S` for `τ`. **The module states this proposition and does not prove it.**

The unit group `Fˣ` carries Mathlib's topology on units (`Units.instTopologicalSpaceUnits`), the
topology induced by `a ↦ (a, a⁻¹)` into `F × Fᵐᵒᵖ`. Inversion is continuous on the nonzero
elements of the normed field `F`, so this is the subspace topology of `F ∖ {0}`, and `Fˣ × Fˣ` has the
product topology. Since `A` is discrete, the continuity hypothesis says that `s` is locally
constant.

The binders `[IsAffineHom G.X.hom]` and `[IsAffineHom C.X.hom]` are part of the data and not
additional hypotheses: the first is required by `LocalSplitCover.pointTopology G`, the topology on
`G(F)` (the scheme `G` is affine because `G → Spec F` is an affine morphism), the second by the
structure `SplitPinning.DerivedCoverPinning` of `q`. The same binders occur in
`LocalSplitCover.CoverTopologyStatement`.

## Relation to Moore's classification of continuous symbols

The module does not import Moore's classification and the statement does not depend on it.
The Library states Moore's classification as `Langlands.KTheory.ArchimedeanMooreSymbolStatement`
(module `Langlands.KTheory.ArchimedeanMooreSymbolStatement`) and proves it as
`Langlands.KTheory.archimedeanMooreSymbol` (module
`Langlands.KTheory.ArchimedeanMooreSymbolProof`). For every Hausdorff, locally compact, separable
commutative topological group `A`, it says that a jointly continuous Steinberg symbol on `ℝˣ` with
values in `A` is `f ∘ realQuadraticHilbertSymbol` for exactly one homomorphism
`f : rootsOfUnity 2 ℝ →* A`, and that a jointly continuous Steinberg symbol on `ℂˣ` with values in
`A` is constant `1`.

A finite discrete group is Hausdorff, locally compact and separable. So for `F = ℝ` every symbol
`s` of the statement is `f ∘ realQuadraticHilbertSymbol` for exactly one homomorphism
`f : {±1} → A`, and for `F = ℂ` every such symbol is the constant symbol `1`. The statement is nevertheless phrased for
an arbitrary continuous symbol and for every field with `RCLike F`, not for `ℝ` and `ℂ`
themselves, and its formulation uses no factorization of `s`. Brylinski–Deligne express the same
classification through the target `K₂^cont(F)` of the universal locally constant symbol, which is
trivial for `F = ℂ` and is `μ(ℝ) = {±1}` with the Hilbert symbol for `F = ℝ`: a continuous symbol
with discrete values factors through it.

The Library's `infinitePlaceSteinbergSymbol` (module
`Langlands.KTheory.NumberFieldHilbertSteinberg`) is the Steinberg symbol at an infinite place of a
number field `K` containing a primitive `n`-th root of unity, on the completion at that place and
with values in the finite group `rootsOfUnity n K`: the real Hilbert symbol `realHilbertSymbol n`
at a real place and the constant symbol `1` at a complex place.

## Origin

The statement is the archimedean case of Brylinski–Deligne, Construction 10.3, for the presented
covers of the Library.

- J.-L. Brylinski and P. Deligne, *Central extensions of reductive groups by `K₂`*, Publ. Math.
  IHÉS 94 (2001), §10.1, Lemma 10.2 and Construction 10.3, printed p. 69 (PDF p. 65), with the
  remarks following Construction 10.3 on printed p. 70 (PDF p. 66). Literature ID
  `brylinski-deligne-2001-central-extensions`. For a local field `F`, including `ℝ` and `ℂ`
  (§10.1), the symbols with values in an abelian group that are locally constant have a universal
  target `K₂^cont(F)`, trivial for `F ≅ ℂ` and equal to the roots of unity `μ_F` with the Hilbert
  symbol otherwise (citing Moore 1968, Theorem 3.1). Lemma 10.2 shows that evaluating a section of
  `K₂` on a scheme `X` of finite type over `F` at the points of `X(F)` and mapping to
  `K₂^cont(F)` gives a locally constant map. Construction 10.3 uses this to push the central
  extension of `G(F)` by `K₂(F)` out along `K₂(F) → K₂^cont(F)` and states that the result is a
  topological central extension of the locally compact group `G(F)` by the finite discrete group
  `K₂^cont(F)`.
- C. C. Moore, *Group extensions of p-adic and adelic linear groups*, Publ. Math. IHÉS 35 (1968):
  Definition 3.1 (Steinberg cocycles, continuous by condition (5)) on printed p. 169; the real
  sign cocycle `b₀`, the subgroup `S₀(A)` and Theorem 3.1 (`S₀(A) = S(A)` for every locally
  compact non-discrete field) on printed p. 170; the remark that bilinear cocycles are
  characterized by one identity, and Theorem 3.2 (the real and complex cases) on printed p. 171,
  with its proof ending on printed p. 172. These are the page numbers printed at the foot of the
  pages, PDF pp. 13–16. Literature ID `moore-1968-group-extensions`.

The topology of Brylinski–Deligne is defined through the multiplicative `K₂`-torsor of the
extension, by Lemma 10.2. In the Library the extension of `G(F)` by `K₂(F)` is given by its
presentation (`SteinbergTorusCover`), not by a torsor, so that construction is not available.
The structure `IsCoverTopology` characterizes a topology instead by properties the topology of
Construction 10.3 has: the projection is a covering map onto `G(F)`, the lifts of the root
subgroups are continuous, and the cover of the torus carries the topology of its continuous
cocycle. Neither source states this characterization or the uniqueness of such a topology; they
are the formulation, derived from the sources, of the existence of the topology of
Construction 10.3, as in `LocalSplitCover.CoverTopologyStatement` for nonarchimedean fields.

A proof would show uniqueness from the big cell: for every cover topology the projection is a
local homeomorphism and `A` is discrete, so the map `U⁻(F) × T̃ × U⁺(F) →` push-out, built from
the root lifts and the torus lift, is a homeomorphism onto the open preimage of the big cell, and
two cover topologies agree on this neighbourhood of `1`. Existence would use that `s` is locally
constant near `(1, 1)`, so that the cocycle of the torus cover is trivial near the identity. This
argument is not part of the module.
