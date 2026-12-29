# Discrete globalization of split `Sp_{2n}` and `SO_{2n+1}` with per-place fixed vectors

This module states Arthur's Lemma 2.3.2 for the split symplectic and odd special orthogonal
groups. It does not prove it.

Source: J. Arthur, *The endoscopic classification of representations: orthogonal and
symplectic groups*, AMS Colloquium Publications 61 (2013), §2.3, Lemma 2.3.2 (p. 84). Arthur
proves a stronger version in §6.2 with the simple invariant trace formula. In Arthur's words:
given the local objects `F`, `G` and `π ∈ Π₂(G)`, there are global objects `Ḟ`, `Ġ`,
`π̇ ∈ Π₂(Ġ)` and a valuation `u` of `Ḟ` such that

1. `(F, G, π) = (Ḟ_u, Ġ_u, π̇_u)`, and
2. for any `v ∉ S_∞(u)` (the archimedean places together with `u`), `π̇_v` has a vector fixed
   by a special maximal compact subgroup of `Ġ(Ḟ_v)`.

The fixed vector may depend on the place. The
[simultaneous formulation](SplitBCDiscreteGlobalizationStatement.md) asks that every vector
in the image of `Tu` be fixed at all finite places away from `u`.

## The statement

`SplitBCDiscreteGlobalizationPerPlaceStatement` (namespace `Langlands.Global.ClassicalMatrixModel`)
says the following. Let:

- `p` be a prime and `F : PadicField p` a `p`-adic field;
- `b : SplitBC.Family` and `n : ℕ`, so that `G(F) = SplitBC.points b n F` is the split
  symplectic group `Sp_{2n}(F)` (`b = .sp`) or the split odd special orthogonal group
  `SO_{2n+1}(F)` (`b = .oddSO`), as a topological group for the canonical topology of `F`;
- `π` be a representation of `G(F)` on a complex vector space `V` that is irreducible
  (`Representation.IsIrreducible`) and square integrable modulo the center
  (`IsSquareIntegrableModCenter π ν`, module
  `Langlands.Representation.MatrixCoefficient.ModuloCenter`), for a Haar measure `ν` on
  `G(F)/Z(G(F))` with a Borel measurable structure.

Then there exist:

- a number field `K`,
- a finite place `u` of `K`, and
- a ring isomorphism `eu : F ≃+* K_u` (`K_u = placeCompletion K (.inr u)`) that is a
  homeomorphism in both directions.

These satisfy the following. Fix any central split torus data `(T, i, hi, I, e, hc)` of
`Ġ = splitBC K b n`, of the kind used by the Library's quotient `L²` spaces, and assume Haar
measure on `normOneSubgroup K Ġ` is right invariant. Write `νQ` for the canonical quotient
measure `positiveRationalQuotientHaarMeasure`, and `R` for the right action
`quotientL2RightAction` of `Ġ(𝔸_K)` on `QuotientL2 K Ġ T i νQ`. That space is
`L²(Ġ(K) A_Ġ^+ \ Ġ(𝔸_K))`; `Ġ` is semisimple, so in practice the torus is trivial. Then there
is a submodule `P` with the following properties:

- `P` is closed, nonzero and `R`-invariant;
- every closed `R`-invariant subspace `Q ≤ P` is `⊥` or `P`. So `P` is an irreducible summand
  of the discrete spectrum, that is, a representation `π̇ ∈ Π₂(Ġ)`;
- (component at `u`) there is a nonzero linear map `Tu : V → P` with
  `Tu (π g y) = R (ofPlace K Ġ (.inr u) (finitePointsHomeomorph u F eu heu heu' g)) (Tu y)`.
  Here `finitePointsHomeomorph` (module `Langlands.Global.ClassicalMatrixModel`) is the
  topological group isomorphism `G(F) ≃ Ġ(K_u)` that applies `eu` to the matrix entries, and
  `ofPlace` (module `Langlands.Global.AdelicLocalInclusion`) is the inclusion of the
  `u`-component into `Ġ(𝔸_K)`;
- (unramified outside `u` and the archimedean places) for every finite place `v ≠ u` there is
  a nonzero `x ∈ P` fixed by `R (ofPlace K Ġ (.inr v) k)` for all
  `k ∈ integralSubgroup K b n v`.

## How the Lean statement renders Arthur's lemma

- The global group is the split group `splitBC K b n`. In Arthur's lemma `Ġ` represents a
  simple endoscopic datum over `Ḟ` with `Ġ_u = G`. For the split families `Sp(2n)` and
  `SO(2n+1)` this is the split group of the same type.
- Arthur's condition `π̇_u = π` is rendered by the nonzero `G(F)`-equivariant map from `V` into
  `P`, with `G(F)` acting on `P` through `Ġ(K_u) ≅ G(F)`. `P` is an irreducible unitary
  representation of `Ġ(𝔸_K)`, the restricted tensor product of its local components. Its
  restriction to `Ġ(K_u)` is a multiple of `π̇_u`, so such a map from the irreducible `π`
  exists exactly when the smooth part of `π̇_u` is isomorphic to `π`.
- Arthur's condition (ii) is stated place by place. A vector of `P` fixed by a compact
  subgroup of `Ġ(K_v)` exists exactly when `π̇_v` has a vector fixed by it. The special
  maximal compact subgroup is the integral subgroup `integralSubgroup K b n v` of
  `Langlands.Global.ClassicalIntegralSubgroup`, the stabilizer of a lattice on which the form
  is the Chevalley form, hence hyperspecial at every finite place.
- The archimedean components are not constrained, as in Arthur's lemma.
- Arthur's `Π₂(G)` is the set of square-integrable (discrete series) representations of
  `G(F)`. The center of `Sp_{2n}(F)` is `{±1}` and that of `SO_{2n+1}(F)` is trivial, so square
  integrability modulo the center is square integrability of the matrix coefficients on `G(F)`
  up to a finite group.

## Scope

- Only the split families `Sp_{2n}` and `SO_{2n+1}` are covered here. The even orthogonal and
  unitary families are not.
- The statement is over every `p`-adic field `F`. The number field `K`, the place `u` and the
  identification `eu` are part of the conclusion, as in Arthur's `F = Ḟ_u`.
