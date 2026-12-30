# Globalization of square-integrable representations of quasi-split `SO_{2m+2}`

This module states Arthur's Lemma 2.3.2 for the quasi-split even special orthogonal groups. It
does not prove it.

Source: J. Arthur, *The endoscopic classification of representations: orthogonal and
symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3, Lemma 2.3.2 (p. 84). Arthur
proves a stronger version in §6.2 with the simple invariant trace formula.
Given `F`, a group `G` in the simple elliptic data and `π ∈ Π₂(G)`, there are global objects `Ḟ`, `Ġ`,
`π̇ ∈ Π₂(Ġ)` and a valuation `u` of `Ḟ` such that

1. `(F, G, π) = (Ḟ_u, Ġ_u, π̇_u)`, and
2. for any `v ∉ S_∞(u)` (the archimedean places together with `u`), `π̇_v` has a vector fixed
   by a special maximal compact subgroup of `Ġ(Ḟ_v)`.

The companion module `Langlands.Global.SplitBCDiscreteGlobalizationStatement` states the lemma
for the split groups `Sp_{2n}` and `SO_{2n+1}`.

## The statement

`EvenOrthogonalDiscreteGlobalizationStatement` (namespace
`Langlands.Global.EvenOrthogonalGroupScheme`) says the following. Let:

- `p` be a prime and `F : PadicField p` a `p`-adic field;
- `m : ℕ` and `d_u` a unit of `F`, so that `G(F) = EvenOrthogonal.MatrixModel.points m d_u` is
  the quasi-split special orthogonal group `SO_{2m+2}(F)` of discriminant `d_u` (module
  `Langlands.Endoscopy.Classical.EvenOrthogonalMatrixModel`), as a topological group for the
  canonical topology of `F`. If `m = 0`, require `¬ IsSquare d_u.val` as in
  Arthur §1.2, p. 12, (1.2.3). The local group in this case is a compact norm-one torus.
- `π` be a representation of `G(F)` on a complex vector space `V` that is irreducible
  (`Representation.IsIrreducible`) and square integrable modulo the center
  (`IsSquareIntegrableModCenter π ν`, module
  `Langlands.Representation.MatrixCoefficient.ModuloCenter`), for a Haar measure `ν` on
  `G(F)/Z(G(F))` with a Borel measurable structure.

Then there exist:

- a number field `K`, a finite place `u` of `K`, and a ring isomorphism `eu : F ≃+* K_u`
  (`K_u = placeCompletion K (.inr u)`) that is a homeomorphism in both directions;
- a unit `d` of `K` and a unit `a` of `F` with `eu (d_u a²) = d` in `K_u`;
- a subgroup `Kf v` of `Ġ(K_v)` for every finite place `v`, where `Ġ = evenSO K m d` is the
  quasi-split `SO_{2m+2}` of discriminant `d` over `K` (module
  `Langlands.Global.EvenOrthogonalGroupScheme`).

These satisfy the following:

- for every finite place `v ≠ u`, `IsPlaceSpecialMaximalCompact m d v (Kf v)` (module
  `Langlands.Global.EvenOrthogonalSpecialCompact`). In every presentation of `K_v` as a
  `p`-adic field the pullback is the compact stabilizer of a special vertex in the
  standard apartment and satisfies `SpecialCompactProperties` for the standard pair.
- `Kf v = integralSubgroup K m d v`, the stabilizer of the identity lattice, for all but
  finitely many `v`;
- fix any central split torus data `(T, i, hi, I, e, hc)` of `Ġ`, of the kind used by the
  Library's quotient `L²` spaces, and assume Haar measure on `normOneSubgroup K Ġ` is right
  invariant. Then there are a submodule `P` of `QuotientL2 K Ġ T i νQ` and a linear map
  `Tu : V → P` with `IsDiscreteGlobalization K m d T i hi I e hc u F eu heu heu' du a hd Kf π P Tu`.

## The predicate `IsDiscreteGlobalization`

`IsDiscreteGlobalization K m d T i hi I e hc u F eu heu heu' du a hd Kf π P Tu` (same
namespace) takes the global data above together with `π`, a submodule `P` and a linear map
`Tu : V → P`. Write `νQ` for the canonical quotient measure `positiveRationalQuotientHaarMeasure`,
and `R` for the right action `quotientL2RightAction` of `Ġ(𝔸_K)` on `QuotientL2 K Ġ T i νQ`.
That space is `L²(Ġ(K) A_Ġ^+ \ Ġ(𝔸_K))`; `Ġ` is semisimple for `m ≥ 1`, and then in practice the
torus is trivial. The predicate is the conjunction of:

- `P` is closed, nonzero and `R`-invariant;
- every closed `R`-invariant subspace `Q ≤ P` is `⊥` or `P`. So `P` is an irreducible summand
  of the discrete spectrum, that is, a representation `π̇ ∈ Π₂(Ġ)`;
- (component at `u`) `Tu ≠ 0` and
  `Tu (π g y) = R (ofPlace K Ġ (.inr u) (scaledPointsHomeomorph (.inr u) eu heu heu' du a hd g)) (Tu y)`.
  Here `scaledPointsHomeomorph` (module `Langlands.Global.EvenOrthogonalSpecialCompact`) is the
  topological group isomorphism `G(F) ≃ Ġ(K_u)`, `g ↦ eu (h_a g h_a⁻¹)` with the diagonal
  matrix `h_a = squareScaling m a`, and `ofPlace` (module `Langlands.Global.AdelicLocalInclusion`)
  is the inclusion of the `u`-component into `Ġ(𝔸_K)`;
- (fixed vectors outside `u` and the archimedean places) for every `y ∈ V`, every finite place
  `v ≠ u` and every `k ∈ Kf v`, `R (ofPlace K Ġ (.inr v) k) (Tu y) = Tu y`. The whole image of
  `Tu` is fixed at all these places at once.

The predicate lets later statements about the same global datum, such as the factorization of
global intertwining operators at `u`, quantify over it without restating it.

## How the Lean statement renders Arthur's lemma

- The global group is the quasi-split group `evenSO K m d`. In Arthur's lemma `Ġ` represents a
  simple endoscopic datum over `Ḟ` with `Ġ_u = G`. For the quasi-split even orthogonal family
  this is a quasi-split `SO_{2m+2}` over `Ḟ` whose discriminant has the square class of `d_u`
  at `u`.
- Arthur's `Ġ_u = G` is rendered by the isomorphism `scaledPointsHomeomorph`. The global
  discriminant `d` need only agree with `d_u` up to the square `a²`; conjugation by `h_a`
  identifies `points m d_u` with `points m (d_u a²)`. This specific isomorphism
  `G(F) ≃ Ġ(K_u)` appears in the predicate. For flags `⟨c, none⟩` it identifies the
  local standard parabolic, Levi and unipotent radical with the corresponding
  subgroups over `K_u` obtained from `Ġ` (`scaledPointsHomeomorph_mem_standardParabolic_iff`
  and its Levi and unipotent versions).
- Arthur's condition `π̇_u = π` is rendered by the nonzero `G(F)`-equivariant map from `V` into
  `P`, with `G(F)` acting on `P` through `Ġ(K_u) ≅ G(F)`. `P` is an irreducible unitary
  representation of `Ġ(𝔸_K)`, the restricted tensor product of its local components. Its
  restriction to `Ġ(K_u)` is a multiple of `π̇_u`, so such a map from the irreducible `π`
  exists exactly when the smooth part of `π̇_u` is isomorphic to `π`.
- Arthur's condition (ii) asks for some special maximal compact subgroup at each `v`. The Lean
  statement fixes a subgroup `Kf v` adapted to the standard pair of torus and minimal parabolic.
  This is no loss: `Ġ(K_v)` acts transitively on the pairs of an apartment and a chamber in it,
  so any special maximal compact subgroup is conjugate to one adapted to the standard pair, and
  `π̇_v` then has a vector fixed by the conjugate. The adapted choice lets the spherical vectors
  at `v` be paired with the Satake parameters of the standard torus.
- At all but finitely many `v` the statement asks `Kf v` to be the integral subgroup. Where
  `v ∤ 2` and `d` is a unit at `v`, that subgroup is the stabilizer of a self-dual lattice,
  hence hyperspecial. Every automorphic representation is unramified for it at almost all
  places.
- Condition (ii) is stated place by place in Arthur's lemma. The Lean statement asks instead
  that the image of `Tu` be fixed by `Kf v` at all finite `v ≠ u` jointly. This is equivalent by
  the tensor product theorem (Flath): the smooth `K_∞`-finite vectors of `P` form a restricted
  tensor product `⊗'_v π̇_v`, taken with respect to vectors fixed by the integral subgroups. If
  each `π̇_v` (`v ≠ u` finite) has a nonzero vector `ξ_v` fixed by `Kf v`, with `ξ_v` the
  distinguished vector wherever `Kf v` is the integral subgroup, choose a nonzero `ξ_∞` in the
  archimedean factor and an isomorphism `ι : V ≅ π̇_u`. Then `Tu y = ξ_∞ ⊗ ι(y) ⊗ (⊗_v ξ_v)` has
  this property. Conversely, any `y` with `Tu y ≠ 0` gives a nonzero vector of `P` fixed at every
  `v ≠ u`.
- The archimedean components are not constrained, as in Arthur's lemma.
- Arthur's `Π₂(G)` is the set of square-integrable (discrete series) representations of
  `G(F)`. The center of `SO_{2m+2}(F)` is `{±1}` for `m ≥ 1`, so square integrability
  modulo the center is square integrability of the matrix coefficients on `G(F)` up to a
  finite group.

## Scope

- Only the quasi-split special orthogonal groups `SO_{2m+2}` are covered here, not the full
  orthogonal groups `O_{2m+2}`.
- The statement allows every `p`-adic field `F`. Only the split binary case is
  excluded by the restriction on `d_u` (see also Arthur §6.2, pp. 308–310, 317). The number field
  `K`, the place `u`, the identification `eu`, the global discriminant `d` and the subgroups
  `Kf v` are part of the conclusion, as in Arthur's `F = Ḟ_u`.
