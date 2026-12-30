# The unramified intertwining integrals of split `Sp_{2n}` and `SO_{2n+1}` away from a finite place

Module `Langlands.Global.SplitBCUnramifiedGindikinKarpelevichStatement`, namespace
`Langlands.Global.ClassicalMatrixModel`. The module states one proposition,
`SplitBCUnramifiedGindikinKarpelevichStatement`, without proof. Its local data are defined in
`Langlands.Global.SplitBCUnramifiedConstant`.

## Source

- J. Arthur, *The endoscopic classification of representations: orthogonal and symplectic
  groups*, §2.3, pp. 84–85. The global operator `M_{P'|P}(π̇_λ)` is the continuation of
  `⊗_v J_{P'_v|P_v}(π̇_{v,λ})`, and (2.3.13)–(2.3.14) write it as
  `r_{P'|P}(π̇_λ) ⊗_v R_{P'|P}(π̇_{v,λ})`, with `r_{P'|P}(π̇_λ)` the continuation of the product
  `∏_v r_{P'|P}(π̇_{v,λ})`. Arthur does not spell out the unramified places. For
  `⊗_v R_{P'|P}(π̇_{v,λ})` to act on the restricted tensor product, `R_{P'|P}(π̇_{v,λ})` must fix the
  unramified vector at almost every `v`. Equivalently, `J_{P'_v|P_v}(π̇_{v,λ})` acts on it by the
  scalar `r_{P'|P}(π̇_{v,λ})`. The formula of Gindikin–Karpelevich computes that action.
- R. P. Langlands, *Euler products* (1971); W. Casselman, *The unramified principal series of
  p-adic groups I*, Compositio Math. 40 (1980), Theorem 3.1. The intertwining integral of the
  normalized `K`-fixed vector of an unramified principal series, for the integral
  subgroup of volume one and `|χ(α^∨(ϖ))| < 1` for all moving roots, is
  `∏_α (1 - q⁻¹ χ(α^∨(ϖ))) / (1 - χ(α^∨(ϖ)))` (formula of Gindikin–Karpelevich).
  Outside this region the formula is meromorphic. A value assigned by total
  division at a pole does not represent an integral or a continued value there.

This module states the global form of that computation: the integral of an unramified automorphic
function over the finite adeles away from one finite place `u`, as a product of the local scalars.
It does not identify the local scalars with normalizing factors.

## The objects

The global objects are those of `Langlands.Global.SplitBCPlaceFactorizationStatement`:
`K`, `G = splitBC K b n`, the cuts `c`, chamber weights `e, e'` (`he`, `he'`) with parabolics
`P = P_e`, `P' = P_{e'}`, the finite place `u`, the quotient
`(N_P ∩ N_{P'})(𝔸^{∞,u}) \ N_{P'}(𝔸^{∞,u})` (`AwayQuotient K b n e e' (finiteAwaySubgroup K b n u)`)
with its Borel σ-algebra, `IsPinnedAwayMeasure`, and `weylQuotientIntegral`. The local objects at
a finite place `v` are those of `Langlands.Global.SplitBCUnramifiedConstant`, over
`F_v = CompletionPadic.padicField v`:

- `M = localLevi b F_v c`, its Borel subgroup `B_M = leviBorel b F_v c`, and
  `K_M = leviIntegralSubgroup b F_v v (finiteCompletionEquiv v) … c`, the elements of `M` that lie
  in `integralSubgroup K b n v`;
- `ι_v = finitePlaceEmbedding F_v v (finiteCompletionEquiv v) …`, the embedding of the matrix model
  over `F_v` into `G(𝔸_K)` at `v`;
- `chamberSatakeCharacter v he t`, equal to `χ_t δ_{B_Q}^{1/2}` on `B_M`, where `Q` is the local
  chamber parabolic of `P`;
- `unramifiedConstant v μF he he' t`, the local volume times
  `∏_β (1 - q_v⁻¹ z_β) / (1 - z_β)`.

## The statement

The hypotheses on `P` and `φ` are those of `SplitBCPlaceFactorizationStatement`. They are the
parabolic root presentation `r` with split tori `hA`, `hT`, the structural hypotheses, `𝒦` with
`IsIwasawaCompact` for `P` and `P'` and `IsMaximalCompactSubgroup`, `rho`, `hsmooth`, `hcalc`, and
`φ` with `IsAutomorphicFunctionOn` for `parabolicQuotientSubgroup` of `(P, N_P, M)`. Further:

- `u : FinitePlace K`;
- characters `ψ v` of `F_v` whose underlying additive characters are
  `CuspidalWhittaker.localCharacter K v`, the components of the standard character of `𝔸_K / K`,
  and Haar measures `μF v` on `F_v` self-dual for `ψ v`;
- a Borel measure `mu_fin` on the finite-away quotient with
  `IsPinnedAwayMeasure u μF he he' mu_fin`;
- for every finite place `v ≠ u` and every `k ∈ integralSubgroup K b n v`: the point
  `ofPlace K (splitBC K b n) (.inr v) k` lies in `𝒦`, and `φ (x * ofPlace … k) = φ x` for all `x`.

The conclusion: there is `R : ℝ` such that for every `λ` with `r.IsRegularParameter hA hT R λ`
and every family `t : FinitePlace K → Fin n → ℂˣ` with, for every finite `v ≠ u`,

```
HasSphericalEigencharacter (fun h f m => f (m * h)) K_M B_M (chamberSatakeCharacter v he (t v))
  {f | ∃ y, atPlace K (splitBC K b n) (.inr v) y = 1 ∧ f = fun m => φ_λ (y * ι_v m)},
```

there is `C : ℂ` with

```
HasProd (fun v : {v : FinitePlace K // v ≠ u} => unramifiedConstant v (μF v) he he' (t v)) C
```

and, for every `x ∈ G(𝔸_K)` with `atPlace K (splitBC K b n) (.inr v) x ∈ integralSubgroup K b n v`
for all finite `v ≠ u`,

```
weylQuotientIntegral (finiteAwaySubgroup K b n u).subtype mu_fin φ_λ x = C * φ_λ x,
```

where `φ_λ = hK.parameterTwist φ λ`. That is,
`∫_{(N_P ∩ N_{P'})(𝔸^{∞,u}) \ N_{P'}(𝔸^{∞,u})} φ_λ(n x) dn = (∏_{v ≠ u} c_v(t_v)) · φ_λ(x)`.

The hypothesis supplies an auxiliary spherical vector `Φ_t` on `M(K_v)` with
`Φ_t(b k) = θ_t(b)` for `b ∈ B_M`, `k ∈ K_M`, where
`θ_t = χ_t δ_{B_Q}^{1/2} = χ_t δ_{B_M}^{1/2} δ_Q^{1/2}`.
The fixed slices `m ↦ φ_λ(y ι_v(m))` have the same double-coset eigenvalues
as this vector. They need not transform under `B_M` by `θ_t`. For normalized
induction, generate `σ_v` by the slices of `φ` after multiplying them by
`δ_Q(m)^{-1/2}`. Removing this same factor from the twisted slices gives
the spherical eigenvalues for `σ_v` twisted by `e^{λ H_M}`, with Satake
parameter `t_v`. The family `t` carries the shift by `λ`.
On the GL coordinates of `B_M`, `e^{λ H_M(b)} = ∏_i q_v^{-λ_{j(i)} ord b_ii}`, where `j(i)` is the block of `M` that
contains the coordinate `i`, and the coordinates of the classical factor of `M` are not shifted.
The shifts by `δ_{B_M}^{1/2}` and `δ_Q^{1/2} = e^{ρ_Q H_M}` are part of `θ_t` and not of `t`. The
formula for `c_v(t_v)` is stated for this normalized `t`. `HasSphericalEigencharacter` also asks
for one nonzero `K_M`-fixed slice. The coordinates `i < n` use the first
copy of each GL block and the first half of the residual hyperbolic pairs.

## Remarks

- Why the formula holds. Fix `v ≠ u` and `x` integral at `v`. Put `y = x` with its `v`-component
  replaced by `1`. By left `N_P(𝔸)`-invariance and right `K_v`-invariance, the function
  `g ↦ φ_λ(y ι_v(g))` on `G(K_v)` lies in the representation induced from `Q` of the slices at `y`.
  For `n ∈ N_{Q'}`, write `n = n_Q m(n) k(n)`. The weight of `{n : m(n) ∈ m K_M}` depends only on
  the double coset `K_M m K_M`, so the eigencharacter hypothesis reduces the local integral to the
  integral of the normalized spherical vector of `Ind_{B_Q}^G χ_{t_v}`. That integral is
  `c_v(t_v) φ_λ(x)` by the formula of Gindikin–Karpelevich. The places can be taken one at a time.
  `mu_fin` is the product of the local measures, by uniqueness of invariant measures and its
  pinned volume. With absolute convergence for `Re λ` regular, the integral is the limit of the
  finite partial products. `weylQuotientIntegral` is a Bochner integral, so the convergence is
  needed at every `x` of the conclusion, not only almost everywhere. A pointwise bound
  `|φ_λ(n x)| ≤ C e^{⟨Re λ + ρ + μ, H(n x)⟩}` from moderate growth, as in Langlands' convergence
  argument, gives it.
- The local characters are fixed to be the components of the standard character. Then the volumes
  `localIntegralVolume v (μF v) he he'` are `1` for almost all `v`, so the finite product in
  `IsPinnedAwayMeasure` and the infinite product `C` are meaningful.
- `R` may depend on `φ`. A sufficient estimate for absolute convergence of
  the Euler product is `|z_β| ≤ q_v^{-1-ε}` for every moving root and some
  fixed `ε > 0`. Indeed the difference of each rational factor from `1` is
  bounded by `|z_β| / (1 - |z_β|)` and the number of factors per place is
  bounded. A bound `q_v^{-A} ≤ |t_i(0)| ≤ q_v^A` on the untwisted coordinates
  suffices for this estimate after a sufficiently deep twist in the chamber.
  This argument does not require the coordinates themselves to be bounded
  independently of the residue cardinality.
- Each `c_v(t_v)` depends on `t_v` only through its orbit under the Weyl group of `M`, which
  permutes the roots of `N_{Q'} ∩ N̄_Q`. So the conclusion does not depend on which Satake
  parameter is chosen.
