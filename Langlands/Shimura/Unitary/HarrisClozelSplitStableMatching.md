# Stable matching for the exchange twist

The module `Langlands.Shimura.Unitary.HarrisClozelSplitStableMatching` (namespace
`Langlands.Shimura.HarrisClozel`) proves the stable matching predicate `IsStableFibreMatching`
(module `HarrisClozelAbstractStableMatching`) for the local data of a split place: the group
`G × H` with the exchange twist of an isomorphism `e : H ≃ₜ* G`, the point `(p₁, e⁻¹ p₁)` and the
graph of `e⁻¹`. The tensor `(a, b) ↦ φ a · ψ b` on `G × H` matches the convolution
`φ * (ψ ∘ e⁻¹)` on `G`.

## Setting

`G` and `H` are groups with topologies and `e : H ≃ₜ* G` is an isomorphism of topological groups.
The Library's `exchangeTwist e` (module `HarrisClozelSplitOrbital`) is the involution
`(a, b) ↦ (e b, e⁻¹ a)` of `G × H`; its norm `exchangeNorm e (a, b) = a · e b`.

## Definitions

- `exchangeTwistHom e : G × H →* G × H`: `exchangeTwist e` as a monoid endomorphism (an
  abbreviation).
- `exchangeGraph e : G →* G × H`, `g ↦ (g, e⁻¹ g)` (`exchangeGraph_apply`).
- `exchangeFibreRepresentatives e p₁`: representatives of the twisted classes of the fibre
  `twistedNormFibre (exchangeTwistHom e) (exchangeGraph e p₁)`, consisting of the single point
  `(1, e⁻¹ p₁)`.
- `exchangeStableRepresentatives e p₁`: representatives of the conjugacy classes of
  `conjugateStableSet (exchangeGraph e) (exchangeGraph e p₁)` in `G`, consisting of the single
  point `exchangeNorm e (1, e⁻¹ p₁)`.

## Results

The structural hypotheses of `IsStableFibreMatching`:

- `exchangeTwistHom_involutive`: the exchange twist is an involution.
- `exchangeTwistHom_graph`: the twist fixes every `exchangeGraph e g`; in particular the point
  `exchangeGraph e p₁`.
- `exists_exchangeGraph_eq`: every fixed point of the twist is `exchangeGraph e g` for some `g`.
- `isEmbedding_exchangeGraph`: `exchangeGraph e` is a topological embedding.
- `exchange_commute e hC`: if any two elements of `G` commuting with `p₁` commute with each other,
  then any two elements of `G × H` commuting with `exchangeGraph e p₁` commute with each other.

The fibre and the stable set:

- `exchange_basePoint_mem`: `(1, e⁻¹ p₁)` lies in the fibre of `exchangeGraph e p₁`.
- `exchange_isTwistedConjugate`: every point `y` of this fibre is twisted conjugate to
  `(1, e⁻¹ p₁)`, by `(1, e⁻¹ y.1)`. So the fibre is a single twisted class.
- `exchangeNorm_basePoint`: `exchangeNorm e (1, e⁻¹ p₁) = p₁`;
  `exchangeNorm_mem_conjugateStableSet`: this point lies in the stable set.
- `exchangeStableRepresentatives_conj`: the representative satisfies the conjugation condition of
  `IsStableFibreMatching` with the conjugating element `1`.

Main theorem, `isStableFibreMatching_exchange hC hOrbit hμ φ ψ hφ hψ hφc hψc hy₀ rD rU gU hgU`.
Let `G` and `H` be Hausdorff, locally compact, second countable topological groups with their
Borel σ-algebras, and let `p₁ : G` satisfy

- `hC`: any two elements of `G` commuting with `p₁` commute with each other;
- `hOrbit`: the conjugacy orbit map `twistedOrbitFunction (MonoidHom.id G) p₁ id` is a closed
  embedding.

Let `μ` be a Haar measure on `G`, `ν` a Haar measure on `H` with `MeasurePreserving e ν μ`, and
`φ : G → ℂ`, `ψ : H → ℂ` continuous with compact support. Then for every point `y₀` of the fibre,
all representatives `rD`, `rU` and all conjugating elements `gU` with `hgU`,

`IsStableFibreMatching … hy₀ rD rU gU hgU (μ.prod ν) μ (fun x => φ x.1 * ψ x.2)
  (Hecke.convolutionIntegral μ φ (ψ ∘ e.symm))`.

## Proofs

`exchange_commute`: if `x` commutes with `(p₁, e⁻¹ p₁)`, then `x.1` commutes with `p₁` (first
coordinate) and `e x.2` commutes with `p₁` (second coordinate, after `e`); so the first
coordinates of two such elements commute, and so do the images under `e` of the second
coordinates.

`exchange_isTwistedConjugate`: a point `y` of the fibre satisfies `y.1 · e y.2 = p₁`. The twisted
conjugate of `(1, e⁻¹ p₁)` by `g = (1, e⁻¹ y.1)` is `g⁻¹ (1, e⁻¹ p₁) θ(g)` with
`θ(g) = (e (e⁻¹ y.1), 1) = (y.1, 1)`; its first coordinate is `y.1`, and its second coordinate is
`e⁻¹ (y.1⁻¹ p₁) = y.2`.

`exchangeStableRepresentatives`: a point `u` of the stable set satisfies
`exchangeGraph e u = g⁻¹ (exchangeGraph e p₁) g` for some `g`; the first coordinate gives
`u = g.1⁻¹ p₁ g.1`.

`isStableFibreMatching_exchange`: by `IsStableFibreMatching.of_representatives` (module
`HarrisClozelAbstractStableMatching`) it suffices to prove matching for the base point
`(1, e⁻¹ p₁)`, the one-point representatives above and the conjugating element `1`. Then both
sums have one term. Let `mC` be a right-invariant Haar measure on the twisted centralizer of the
base point and `Φ` the identification `fibreCentralizerConjEquiv` of this centralizer with the
centralizer of `p₁` in `G`. The first coordinate of `Φ c` is that of `c`, so `Φ` agrees with the
Library's `exchangeCentralizerEquiv` (module `HarrisClozelSplitOrbital`); in particular this map
carries `mC` to `Measure.map Φ mC`. The latter is a Haar measure (`isHaarMeasure_map`) and
right-invariant since the centralizer of `p₁` is commutative by `hC`. The Library's
`exchangeTwistedOrbitalIntegral` (module `HarrisClozelSplitOrbital`), applied with the
compatibilities of the two quotient measures and `hOrbit`, gives the equality of the two
remaining terms.

## Scope

- The theorem is abstract: `G`, `H` and `e` are arbitrary. Identifying the local data of the
  Harris division datum at a place of `E` above a split place with these data is not done here.
- Only points `exchangeGraph e p₁` with commutative centralizer and closed conjugacy orbit of
  `p₁` are treated.
- Only tensors `φ ⊗ ψ` of continuous compactly supported functions are treated.

## Origin

Clozel (1991, §4.3, (4.14), printed p. 125) defines the stable twisted orbital integral as the sum
of twisted orbital integrals over the twisted classes with a given norm, and Clozel (1991, §4.4,
(4.15)(i), printed p. 125) calls local functions associated when these equal the stable orbital
integrals on the unitary group. `IsStableFibreMatching` models this equality for abstract local
data. At a place of the totally real field split in the CM field, the twisted group is a product
`G × G` with the exchange twist and the unitary group is `G`; that `φ ⊗ ψ` is then associated with
the convolution `φ * ψ` is the standard computation at split places; the cited passage does not
state it. Here it is a derived result: the twisted fibre is a single class and the
twisted orbital integral is computed by the Library's `exchangeTwistedOrbitalIntegral`.
