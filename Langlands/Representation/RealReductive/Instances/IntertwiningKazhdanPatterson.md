# Real intertwining integrals for the Kazhdan–Patterson double cover at a real place

Module `Langlands.Representation.RealReductive.Instances.IntertwiningKazhdanPatterson`,
namespace `Langlands.RealReductive`. It realizes the component at a real place of the adelic
Kazhdan–Patterson cover of `GL_r` as a finite central covering of `GL_r(ℝ)`, proves that it
is one, and specializes the statements of
`Langlands.Representation.RealReductive.IntertwiningStatements` to it for `n = 2`.

## The local cover at a real place

The adelic cover of `Langlands.KazhdanPatterson.KPEisensteinContinuationStatement` is built
from a `RestrictedProductCocycleData D` (module
`Langlands.Covering.KazhdanPatterson.AdelicCocycle`) on the tame linear levels of `GL_r` over
the completions `K_v` of a number field `K`, with a finite commutative coefficient group `A`.
At each place `v` it has a local central extension `(D.localCocycle v).Extension` of
`GL_r(K_v)` by `A`, with projection
`NormalizedTwoCocycle.Extension.projection (D.localCocycle v)`. A real infinite place `v` is
the place `Sum.inr v`. As in `KPEisensteinContinuationStatement`, the topology of the local
extension is a hypothesis (`TopologicalSpace`, `IsTopologicalGroup` and `IsLocalHomeomorph`
of the projection).

For a number field `K`, a real place `v` (`hv : v.IsReal`), `r : ℕ`, any `n`, a finite
commutative group `A` and such data `D`:

- `realPlaceGLEquiv hv r : GL_r(K_v) ≃ₜ* GL_r(ℝ)`, the isomorphism of topological groups
  induced on matrices and units by the ring isomorphism
  `NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv : K_v ≃+* ℝ`, which is the
  underlying map of the isometry `isometryEquivRealOfIsReal hv` (this gives continuity in
  both directions).
- `kpRealPlaceProjection hv r D`: the projection of `(D.localCocycle (Sum.inr v)).Extension`
  to `GL_r(K_v)` followed by `realPlaceGLEquiv`, a homomorphism onto
  `Langlands.GeneralLinear r ℝ`, the group of `glReal r`.
- `ker_kpRealPlaceProjection`: its kernel is the kernel of the projection, since
  `realPlaceGLEquiv` is injective.
- `isFiniteCentralCover_kpRealPlaceProjection`: if the projection of the local extension is
  a local homeomorphism, then `kpRealPlaceProjection hv r D` is a finite central covering
  (`IsFiniteCentralCover`, module `Langlands.Representation.RealReductive.FiniteCover`).
  Proof: the projection of a cocycle extension is surjective
  (`NormalizedTwoCocycle.Extension.projection_surjective`); a homeomorphism composed with a
  local homeomorphism is a local homeomorphism; the kernel of the projection is the range of
  the inclusion `inl` of the coefficients
  (`NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection`), which is finite because `A`
  is, and central because the cocycle is central (`CentralTwoCocycle.inl_mem_center`).

## The statement

`KPRealPlaceIntertwiningStatement` quantifies over the data of the cover of
`KPEisensteinContinuationStatement` with `n = 2`, but omits that statement's hypotheses
`hcoeff`, `hTor` and `hOpen` and its character `ε` and measure `μ`, which the local
statement does not use. It therefore covers more central extensions of `GL_r(ℝ)` by `{±1}`,
the Kazhdan–Patterson cover among them. It quantifies over a number field `K` with a
primitive square root of unity (`hζ`), `r`, the integer `c`, and the data `hc`, `ρ` (into
`μ_2(K)`), `J`, `hJ`, `s`, `hs` of the cover
`D = WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs`; topologies on all
local extensions making them topological groups with projections that are local
homeomorphisms; and a real place `w`. It asserts
`RealIntertwiningStatements (glReal r) (kpRealPlaceProjection hw r D)`: for every parabolic
pair of `GL_r(ℝ)`, every continuous representation `σ` of `M̃` on a finite-dimensional
complex space and all elements `w̃, w̃₁, w̃₂` of the covering group over `N_K(𝔞)`, the
intertwining integrals converge on a translate of the positive cone, continue
meromorphically on the smooth vectors in the compact picture with singularities on a
locally finite family of affine root hyperplanes, and compose when lengths add. The universe
parameters are `0` for `𝔸 = M_r(ℝ)` and `GL_r(ℝ)`, the universe `u` of `K` for the covering
group, and `u₂` for the representation spaces. The local-homeomorphism hypotheses are
premises of the statement, so it says nothing about topologies for which they fail.

`kpRealPlaceIntertwiningStatement_of` derives it from the three general statements at
universes `0, 0, u, u₂`, by `realIntertwiningStatements_of` and
`isFiniteCentralCover_kpRealPlaceProjection` at the place `Sum.inr w`.

Here the coefficients are the square roots of unity `μ_2(K) = {±1}`, so the covering group
is a central extension of `GL_r(ℝ)` by `{±1}`, and the kernel of the covering is the image
of `{±1}`. For the Kazhdan–Patterson data it is the real double cover of `GL_r(ℝ)`. The
module does not prove that the extension is nonsplit.

## Relation to the Kazhdan–Patterson principal series

The Kazhdan–Patterson sections (`kpEisensteinSections` in
`Langlands.Covering.KazhdanPatterson.KPEisensteinSeries`; Kazhdan–Patterson, *Metaplectic
forms*, Publ. Math. IHÉS 59 (1984), registered source
`kazhdan-patterson-1984-metaplectic-forms`, §II.1, printed pp. 108–110) are functions `f` on
the cover with left covariance `f(m u g) = ω(m) δ_B^{1/2}(m) f(g)` for `m` in the abelian
subgroup `H̃_{n} Z̃` of the covering torus and `u` in the lifted unipotent radical of the
Borel subgroup, with `G̃` acting by right translation; `ω` restricts to an injective
character `ε` on the coefficients, so the sections are genuine. At a real place the local
component of this principal series is a parabolically induced representation in the sense of
`Langlands.Representation.RealReductive.SmoothInduction`, for the minimal parabolic pair of
`GL_r(ℝ)` (the Borel subgroup):

1. `F(g) = f(g⁻¹)` turns left covariance into the right covariance of `inducedSmooth`:
   `F(g m u) = ω(m)⁻¹ δ_B^{-1/2}(m) F(g)`, using that the torus normalizes the unipotent
   radical, and right translation of `f` into left translation of `F`. With
   `δ_B^{1/2}(ã_X) = e^{ρ(X)}`, this is the factor `e^{-(ν + ρ)(X)} σ(m)⁻¹` of
   `inducedSmooth` with `ω` on `Ã` equal to `e^{ν}`.
2. The covering torus `T̃` (the preimage of the diagonal torus) is `M̃ × Ã` with
   `M̃ = p⁻¹({±1}^r)`, since `Ã` is central in `T̃` (the Hilbert symbol `(t, a)_ℝ` is `1` for
   `a > 0`) and meets `M̃` trivially. `T̃` is not abelian, and the abelian subgroup
   `H̃_2 Z̃` has finite index in it. Induction in stages writes the induction from
   `H̃_2 Z̃ Ñ` as the induction from `T̃ Ñ = M̃ Ã Ñ` of `Ind_{H̃_2 Z̃}^{T̃} ω`, a
   finite-dimensional genuine representation `σ ⊗ e^ν` of `M̃ × Ã`.

The statement quantifies over all finite-dimensional continuous `σ` of `M̃`, so it covers these
genuine representations. The identifications in 1 and 2 explain the statement; the module
does not prove them.

## Source

- Wallach, *Real Reductive Groups I* (1988), §2.1.1, printed p. 42: real reductive groups
  include finite coverings.
- Kazhdan and Patterson (1984), §II.1, printed pp. 108–110, for the sections `𝓕₀(ω)`, the
  intertwining operators `I_w` and their factorization into local intertwining operators.
- Knapp, *Representation Theory of Semisimple Groups* (1986), Ch. VII ((7.2), (7.20),
  Propositions 7.8 and 7.10, Theorem 7.12 and Corollary 7.13, printed pp. 168–185), for the
  form of the three statements.
