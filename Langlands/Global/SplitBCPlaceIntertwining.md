# Place-by-place intertwining integrals for split `Sp_{2n}` and `SO_{2n+1}`

Module `Langlands.Global.SplitBCPlaceIntertwining`.

## Mathematical context

Let `K` be a number field, `G = splitBC K b n` the split group `Sp_{2n}` or `SO_{2n+1}` over `K`,
`M` the standard Levi subgroup of the cuts `c`, and `P = P_e`, `P' = P_{e'}` the block parabolics
of two chamber weights `e`, `e'` (module `Langlands.Global.SplitBCSameLeviIntertwining`), with
unipotent radicals `N_P`, `N_{P'}`. The global operator `M_{P'|P}(λ)` of
`sameLeviIntertwiningOperator` is

`M_{P'|P}(λ)φ(x) = m_{P'}(x)^{-λ'} ∫_{(N_{P'}(K) ∩ N_P(𝔸)) \ N_{P'}(𝔸)} φ_λ(n x) dn`,

where `φ_λ = φ · m_P^λ` and `λ'` is `λ` transported to `X^*(P') ⊗ ℂ` through `M`. In the proof of
Proposition 2.3.1, Arthur (*The endoscopic classification of representations: orthogonal and
symplectic groups*, AMS Colloquium Publications 61, 2013, §2.3, pp. 83–86, (2.3.13)–(2.3.14))
writes `M_{P'|P}(λ)` as the product over the places `v` of the local operators of `G(K_v)`, for
measures on the local quotients `(N_P ∩ N_{P'})(K_v) \ N_{P'}(K_v)` whose product is the global
measure. This module provides the integrals and measures needed for that factorization: the
integral at one finite place `u`, the integrals over the archimedean points and over the finite
adeles away from `u`, the normalization of the measure away from `u`, and the compatibility of
three measures with the global one. It makes no assertion of factorization; it defines the
objects and proves one computation (the slice theorem below).

The factorization into three pieces (the place `u`, the archimedean places, the finite places
other than `u`) and the normalization of the measure away from `u` by the volume of the integral
points are derived from Arthur's argument: the place `u` is the one where the local identity is
to be proved, the finite places other than `u` are where the Gindikin–Karpelevich formula
applies, and the archimedean places are treated separately.

## Generic definitions (namespace `Langlands.Global.AdelicGroupPoints`)

- `placeTrivialSubgroup F G S`: for a set `S` of places of the number field `F`, the subgroup of
  `G(𝔸_F)` of the adelic points whose components `atPlace F G i x` are `1` for all `i ∈ S`. For
  `S = {u}` it is the group `G(𝔸^u)` of points away from `u`. Proved:
  `mem_placeTrivialSubgroup_iff`; `ofPlace_mem_placeTrivialSubgroup` (a point of `G(F_i)`
  placed at `i ∉ S` is trivial on `S`); `ofPlace_atPlace_inv_mul_mem` (every `x` is
  `ι_i(x_i) · y` with `y` trivial at `i`).
- `weylQuotientIntegral θ mu Φ x`: for a group homomorphism `θ : H → X`, subgroups `N, N'` of
  `H` and a measure `mu` on the left quotient `WeylQuotient N N' 1 = (N ∩ N') \ N'`, the integral
  `∫_{(N ∩ N') \ N'} Φ(θ(n) x) dn` of `Φ : X → ℂ`, evaluated at the representative
  `Quotient.out q ∈ N'` of each class `q`. Lean's Bochner integral makes it `0` where the
  integrand is not integrable.

### Theorem `weylQuotientIntegral_slice`

Let `G` be a locally compact non-archimedean group, `Q`, `Q'` parabolic decompositions with the
common Levi subgroup `M` (`LeviParabolic M`), `π` a representation of `M`, and
`J : I_Q(π) → I_{Q'}(π)` an intertwining map given by the same-Levi integral against `mu`
(`LeviParabolic.Realizes`, module `Langlands.Endoscopy.GenericIntertwining.SameLevi`). Let
`θ : G → X` be a homomorphism, `f` a section of `I_Q(π)`, `T` a smooth functional of `π`
(`SmoothDual π`), `y ∈ X`, and `Φ : X → ℂ` with `Φ(θ(g) y) = T(f(g))` for all `g ∈ G`. Then for
all `g ∈ G`,

`weylQuotientIntegral θ mu Φ (θ(g) y) = T((J f)(g))`.

Proof. `LeviParabolic.Realizes` gives a function `E` on `(N_Q ∩ N_{Q'}) \ N_{Q'}` with
`E(class of n) = f(n g)` whose weak integral (`HarmonicAnalysis.SmoothWeakIntegral.HasIntegral`)
is `(J f)(g)`; testing it against `T` gives `∫ T(E(q)) dq = T((J f)(g))`. The integrands agree
pointwise: `Φ(θ(n) θ(g) y) = Φ(θ(n g) y) = T(f(n g)) = T(E(q))` for the representative `n` of
`q`, using `Quotient.out_eq`.

In the global application `θ` is the embedding of `G(K_u)` at the place `u`, `Φ = φ_λ` and `y`
runs over the adelic points trivial at `u`, so that the hypothesis says that the slices
`g ↦ φ_λ(ι_u(g) y)` are scalar tests of one section, and the conclusion computes the slices of
the place integral at the parameters where the local operator is the integral.

## Definitions for `splitBC K b n` (namespace `Langlands.Global.ClassicalMatrixModel`)

- `chamberUnipotentAdelicPoints K b n e`: `N_P(𝔸)`, the adelic points of the image of
  `chamberUnipotentHom K b n e ≫ chamberParabolicHom K b n e`, a subgroup of `G(𝔸_K)`.
- `awayWeylIntegral e e' S mu Φ x`: the integral of `Φ(n x)` over
  `(N_P ∩ N_{P'})(𝔸^S) \ N_{P'}(𝔸^S)`, where `𝔸^S` means the points trivial at the places of `S`
  (`weylQuotientIntegral` for the inclusion of `placeTrivialSubgroup K G S`).
- `finitePlaceEmbedding F v eF heF heF'`: for a finite place `v` and a `p`-adic field `F`
  identified with `K_v` by a ring isomorphism `eF` that is a homeomorphism, the embedding
  `SplitBC.points b n F.Carrier → G(𝔸_K)` at `v` (`finitePointsHomeomorph`, then `ofPlace`).
- `finitePlaceIntertwining F v eF heF heF' he he' hK hK' mu φ lam x`: Arthur's local operator
  at the finite place `v`, acting on functions on `G(𝔸_K)`:
  `m_{P'}(x)^{-λ'} ∫_{(N_Q ∩ N_{Q'}) \ N_{Q'}} φ_λ(ι_v(n) x) dn`, where `Q`, `Q'` are the local
  chamber parabolics `SplitBC.chamberParabolic F c (-e)`, `SplitBC.chamberParabolic F c (-e')`
  of the matrix model over `F`. By `finitePointsHomeomorph_mem_chamberUnipotent_iff_mem_N`
  (module `Langlands.Global.SplitBCChamberLocalization`), `N_Q`, `N_{Q'}` correspond to the
  `K_v`-points of `N_P`, `N_{P'}`. The height factors are those of
  `sameLeviIntertwiningOperator` (`IsIwasawaCompact.heightPower`, `IsIwasawaCompact.parameterTwist`).
- `archimedeanSubgroup K b n`: the adelic points trivial at all finite places, `G(𝔸_∞)`.
- `finiteAwaySubgroup K b n u`: the adelic points trivial at the archimedean places and at
  `u`, `G(𝔸^{∞,u})`.
- `AwayQuotient K b n e e' H`: the quotient `(N_P(𝔸) ∩ H ∩ N_{P'}(𝔸)) \ (N_{P'}(𝔸) ∩ H)`, as
  `WeylQuotient` of the subgroups `subgroupOf H`.
- `LocalQuotient F he he'`: the quotient `(N_Q ∩ N_{Q'}) \ N_{Q'}` of the local chamber
  parabolics of the labels `-e`, `-e'` over `F`.

All measures on these quotients are Borel measures for the quotient topology, as for
`splitBCArthurMeasure`.

### Normalization away from `u`

- `localIntegralVolume v μF he he'`: for a finite place `v`, `F = CompletionPadic.padicField v`
  (identified with `K_v` by `finiteCompletionEquiv v`) and a self-dual Haar measure `μF` on `F`
  for a character `ψ` (`LocalFactor.PadicAbelian.SelfDualHaar`), the measure, for Arthur's
  measure `splitBCArthurMeasure F b n μF Q Q'`, of the image in `(N_Q ∩ N_{Q'}) \ N_{Q'}` of the
  points of `N_{Q'}` lying in `integralSubgroup K b n v` (module
  `Langlands.Global.ClassicalIntegralSubgroup`): the volume of
  `(N_P ∩ N_{P'})(𝒪_v) \ N_{P'}(𝒪_v)` in Arthur's normalization.
- `IsPinnedAwayMeasure u μF he he' mu`: for a family of characters `ψ v` of the completions
  `K_v` and self-dual Haar measures `μF v`, a Borel measure `mu` on
  `(N_P ∩ N_{P'})(𝔸^{∞,u}) \ N_{P'}(𝔸^{∞,u})` is pinned if
  1. it is invariant under right translation by `N_{P'}(𝔸^{∞,u})`
     (`QuotientIntegration.rightTranslate`),
  2. it is finite on compact sets, and
  3. the image of the points of `N_{P'}(𝔸^{∞,u})` whose components at every finite `v ≠ u` lie
     in `integralSubgroup K b n v` has measure `∏ᶠ_{v ≠ u} localIntegralVolume v (μF v) he he'`
     (a finite product, `finprod`).

  This image is the image of a compact open subgroup; mathematically, a right-invariant Radon
  measure on the quotient is then determined by its value there (uniqueness of invariant
  measures on `(N_P ∩ N_{P'}) \ N_{P'}`, which this module does not prove). When the `ψ v` are the local components of one
  character of `𝔸_K / K`, all but finitely many factors of the product are `1`; for an arbitrary
  family the convention of `finprod` (value `1` when infinitely many factors differ from `1`)
  applies, and the predicate carries no information about the infinite product.

### Compatibility with the global measure

- `IsFubiniCompatible F u eF heF heF' he he' mu_u mu_inf mu_fin`: Borel measures `mu_u` on
  `LocalQuotient F he he'` (the quotient at the finite place `u`, with `F ≅ K_u`), `mu_inf` on
  `AwayQuotient K b n e e' (archimedeanSubgroup K b n)` and `mu_fin` on
  `AwayQuotient K b n e e' (finiteAwaySubgroup K b n u)` are compatible if for every measurable
  `f : G(𝔸_K) → [0, ∞]` with `f(m y) = f(y)` for all `m ∈ N_P(𝔸)`,

  `∫ f(n) dn = ∫ ∫ ∫ f(ι_u(n_u) n_∞ n^{∞,u}) dn^{∞,u} dn_∞ dn_u`,

  where the left side integrates over `(N_{P'}(K) ∩ N_P(𝔸)) \ N_{P'}(𝔸)` for the measure
  `intertwiningMeasure` (Haar measure of `N_{P'}(𝔸)` with `vol(N_{P'}(K) \ N_{P'}(𝔸)) = 1`), the
  measure of `sameLeviIntertwiningOperator`, and the right side uses the representatives
  `Quotient.out` of the three local quotients. Since the components of an adelic point at
  different places commute and `f` is left `N_P(𝔸)`-invariant, both sides are independent of
  the representatives. The integrals are lower Lebesgue integrals (`lintegral`).

## Scope

Only the split families `Sp_{2n}` and `SO_{2n+1}`; the place `u` and the places away from `u` are
finite places. The module defines the place integrals and measure conditions; it proves
`weylQuotientIntegral_slice` and the elementary facts on `placeTrivialSubgroup`, and it states
no factorization, convergence or Gindikin–Karpelevich result.
