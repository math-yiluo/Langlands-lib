# The Whittaker coefficients of the exceptional forms of Kazhdan and Patterson

The module `Langlands.Covering.KazhdanPatterson.KPThetaWhittakerStatement` states the limit
formula of Theorem II.2.2 of Kazhdan and Patterson (§II.2, pp. 118–120) in the corrected form of
their Corrections (1985). Let `θ(·, f₀)` be a residue of the Eisenstein series of the number field
cover of `GL_r(𝔸_K)` at an exceptional quasicharacter `ω`. The formula expresses the Whittaker
coefficient `∫_{N(K) \ N(𝔸_K)} θ(n, f₀) ψ̄(n) dn`, for `f₀` coming from a pure tensor, through the
local Jacquet integrals of §I.3, weighted by a function `c` on the adelic torus cover.

The statement is a consequence of Theorem II.2.2, not the full theorem. The theorem also puts `c`
in the subspace `U⁰(ω)` cut out by the relations `(*)` of p. 119. Here `c` is only required to
satisfy the transformation law of the larger space `U(ω)` (see "The coefficient function" below).
The module states the formula and does not prove it.

## Definitions

Throughout, `p : E →* GL_r(𝔸_K)` is a cover with a lift `s` of the rational points and a lift
family `U : UnipotentLiftFamily p s` of the unipotent radicals of the standard maximal parabolic
subgroups. `ψ : AddChar (Adeles K) Circle` is an additive character.

- `blockSimpleRootEntry X` is the entry in the last row and the first column of an `a × b` matrix
  `X`, and `0` if the matrix is empty. In the radical of the block shape `(a, b)` of `GL_{a+b}` it
  is the entry `(a - 1, a)`, the only entry of the radical on a simple root.
- `blockWhittakerAverage u ψ φ e = ∫ ψ(-X̃_{a-1,0}) φ(u(X̃) e) dX`, the integral over the matrices
  `X` with entries in `𝔸_K / K` for the Haar probability measure `matrixQuotientHaar K a b`, where
  `X̃ = matrixLift X` picks an adelic representative of each entry. This is the twisted form of the
  average `borelConstantTerm` iterates. When `ψ` is trivial on `K` and `φ` is left invariant
  under the rational points of the radical, the integrand does not depend on the representatives.
- `borelWhittakerCoefficient U ψ φ` applies `blockWhittakerAverage` along `U.lift` for the shapes
  `(r - k, k)`, `k = 0, 1, …, r - 1`, in this order. The radical of shape `(r - k, k)` is the
  upper-right block of the entries in the first `r - k` rows and the last `k` columns, and its
  average is twisted by `ψ̄` of the entry `(r - k - 1, r - k)`. For `r = 3` and `k = 2` it consists
  of the entries `(0, 1)` and `(0, 2)` (indices from `0`). For `r = 2` the result is `∫_{𝔸_K/K} φ(ũ(x) e) ψ̄(x) dx`. In general
  it is the Whittaker coefficient `e ↦ ∫_{N(K) \ N(𝔸_K)} φ(ñ e) ψ̄(∑ᵢ n_{i,i+1}) dn` for the Haar
  probability measure, under the hypotheses of `borelConstantTerm`, when `ψ` is trivial on `K`.
  After the step for the shape `(r - k, k)`, the function transforms under the lifted entries above
  the diagonal in the last `k` columns (the union of the radicals of the shapes `(r - j, j)`,
  `j ≤ k`) by `ψ` of their simple root entries. The next step therefore integrates in
  effect over one column, and Fubini's theorem along the normal subgroup of the last column, with
  induction on `r`, gives the integral over `N(K) \ N(𝔸_K)`.
- `simpleRootEntrySum X = ∑ᵢ X_{i,i+1}`.
- `kpPlaceSetWhittakerIntegral U μ ψ G f η` is the Bochner integral
  `∫ f(η s(P_{w₀})⁻¹ ñ(Y)) ψ̄(∑ᵢ Y_{i,i+1}) dY`. It runs over the coordinates `Y` of `N(𝔸_K)` (the
  entries `i < j`) whose lift `ñ(Y) = borelUnipotentLift U (weylInversionMatrix w₀ Y)` lies in
  the set `G`. The measure is the product of copies of `μ`, and `P_{w₀}` is the permutation matrix
  of the longest permutation `w₀ = Fin.revPerm`.

For the restricted product data `D` of the number field cover:

- `kpRestrictedLocalSubgroup D H` is the subgroup of the restricted families of local cover
  elements whose component at every place `v` lies in `H v`. `kpAdelicLocalProduct D H` is its
  image under `D.coverMap` in the adelic cover, the restricted product of the subgroups `H v`.
- `kpPlaceSetCover D S` is the image of the restricted families whose component at every place
  `v ∉ S` lies in `D.liftedLevel v`. This lifted level is the lift of `GL_r(𝒪_v)` at the places
  with `|n|_v = 1` and the trivial group at the others. The images of the families supported at
  one place `w ∈ S` contain the central `μ_n`. So, when `S` contains the archimedean places and the
  places with `|n|_v < 1`, the group `kpPlaceSetCover D S` is the preimage of
  `∏_{v ∈ S} GL_r(K_v) × ∏_{v ∉ S} GL_r(𝒪_v)`. This is the group `G̃_𝔸(S)` of p. 119.
- `kpLocalTorusPreimage D v` and `kpAdelicTorusPreimage D` are the preimages `H̃_v` and `H̃_𝔸` of
  the diagonal tori.
- `IsKPLocalMaximalAbelianFamily D H` says that every `H v` is a maximal commutative subgroup of
  `H̃_v`, and that for almost all `v` it contains the elements of the lifted level over diagonal
  matrices. The restricted product `H̃_{*,𝔸} = kpAdelicLocalProduct D H` is then the maximal
  abelian subgroup of §II.1, the restricted product of local maximal abelian subgroups `H̃_{*,v}`.
- `kpWhittakerCorrection r S` is the factor of the Corrections
  `T(S) = ∏_{v ∈ S, v ∤ ∞} (1 + q_v⁻¹)(1 + q_v⁻¹ + q_v⁻²) ⋯ (1 + q_v⁻¹ + ⋯ + q_v^{-(r-1)})`, where
  `q_v` is the absolute norm `Ideal.absNorm` of the prime of `v`. In Lean it is the product over
  `k < r` of `∑_{j ≤ k} q_v^{-j}`, and the archimedean places contribute `1`.
- `kpRationalPowerCenterTorus D c σ` is the subgroup of the rational diagonal matrices whose image
  under `σ` lies in `kpPowerCenterPreimage D c`, the group `H̃_{n,𝔸} Z̃_𝔸`. Its image under `σ` is
  `H*_{n,k} Z*_k` of p. 109.
- `IsKPStarCharacter D c σ Hs hc ω ω'` says that `ω'` is a continuous quasicharacter of the
  subgroup `Hs ⊇ H̃_{n,𝔸} Z̃_𝔸`, equal to `ω` on `H̃_{n,𝔸} Z̃_𝔸`, and equal to `1` at the elements of
  `Hs` that are images under `σ` of rational diagonal matrices.

## The statement

`KPThetaWhittakerProperties D c hOpen hπ hA σ hσ ε μ` asserts the following.

Take the data of `KPExceptionalResidueProperties`:

- an exceptional quasicharacter `ω` of `kpPowerCenterPreimage D c` extending `ε`, with real
  exponent `l`;
- root Hecke characters `χ i j` with completed L-functions `Λ i j`;
- a function `Eis` that equals the Eisenstein series on the dominant cone and is meromorphic on the
  open set `U`;
- a residue `θ` of `Eis` at `0` on `𝓕₀(ω) = kpEisensteinSections D c σ hOpen hπ hA hσ ω`, in the
  sense of `IsKPExceptionalResidue`.

Take also:

- a family `H` with `IsKPLocalMaximalAbelianFamily D H` whose restricted product `H̃_{*,𝔸}`
  contains `H̃_{n,𝔸} Z̃_𝔸` (`hc`) and lies in the preimage of the Borel subgroup (`hB`);
- a quasicharacter `ω'` of `H̃_{*,𝔸}` with `IsKPStarCharacter`;
- a continuous additive character `ψ` of `𝔸_K` that is trivial on `K` and not trivial.

Then there is a function `C` on the cover with

    C(h η) = (ω'(h) δ_B^{1/2}(h))⁻¹ C(η)     (h ∈ H̃_{*,𝔸}, η ∈ H̃_𝔸)

with the following property. Let `f₀ ∈ 𝓕₀(ω)`, and let `f` be in
`𝓕_*(ω') = borelInducedFunctions … H̃_{*,𝔸} hB ω'` with

    f₀(g) = ∑'_{t ∈ H_K / H*_{n,k} Z*_k} f(σ(t) g)

for every `g` (`H_K` the rational diagonal matrices, `Quotient.out` a representative of each
coset). Assume that `f` is a pure tensor: there are functions `F v` on the local covers
`(D.localCocycle v).Extension`, with `F v = 1` on the lifted level `D.liftedLevel v` for almost all
`v`, such that
`f(D.coverMap x) = ∏ᶠ_v F v (x_v)` for every restricted family `x : D.RestrictedLocalCovers`. Since
`D.coverMap` is surjective (`RestrictedProductCocycleData.coverMap_surjective`), this determines
`f`, and the product has only finitely many factors different from `1`. Then, along the finite sets
`S` of places ordered by inclusion,

    T(S)⁻¹ ∑ᶠ_{η ∈ H̃_{*,𝔸}(S) \ H̃_𝔸(S)} C(η) Λ_S(η, f)  ⟶  ∫_{N(K) \ N(𝔸_K)} θ(n, f₀) ψ̄(n) dn.

Here `H̃_𝔸(S) = H̃_𝔸 ∩ G̃_𝔸(S)` and `H̃_{*,𝔸}(S) = H̃_{*,𝔸} ∩ G̃_𝔸(S)`. The sum runs over the right
cosets (`QuotientGroup.rightRel` of `subgroupOf`), with `η` the representative `Quotient.out`. The
integral `Λ_S(η, f)` is `kpPlaceSetWhittakerIntegral` for the set `G̃_𝔸(S)`. The right side is
`borelWhittakerCoefficient` of `θ f₀` at `1`.

The summand does not depend on the representative: for `h ∈ H̃_{*,𝔸}(S)` the law of `f` gives
`Λ_S(hη, f) = ω'(h) δ_B^{1/2}(h) Λ_S(η, f)`, which cancels the law of `C`. The sum over
`H_K / H*_{n,k} Z*_k` is well defined for the same reason. `σ(m)` for `m` in the subgroup is central
in `H̃_𝔸`, lies in `H̃_{*,𝔸}`, and is killed by `ω'`. Its modulus is `1` by the product formula.

`KPThetaWhittakerStatement` asserts `KPThetaWhittakerProperties` for the cover built from the
Hilbert symbol of Kazhdan and Patterson (`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), with
parameter `c` and its rational splitting `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`. It
quantifies over every injective character `ε` of `μ_n(K)` and every additive Haar measure `μ` on
`𝔸_K` with `meas(𝔸_K / K) = 1` (`IsCovolumeOneAdeleHaar`). The hypotheses on the local Steinberg
data are those of `KPExceptionalResidueStatement`. The statement also assumes
`CompactSpace (AdeleQuotient K)`, which the Haar probability measures of the Whittaker averages
use.

## Relation to Kazhdan and Patterson

- **The theorem as printed.** On p. 120: "There exists `c ∈ U⁰(ω)` so that, when `f₀ ∈ 𝓕₀(ω)` is
  such that `f_* = ⊗ f_{*,v}`, then
  `∫_{N*_{+,k}\N*_{+,𝔸}} ē(n) θ(n, f₀) dn = ∑_{η ∈ H̃_{*,𝔸}\H̃_𝔸} c(η) ∏_v ⟨λ_{η_v}, f_{*,v}⟩`."
  The derivation on p. 119 first finds, for each `S`, a function `c_S` on `H̃_𝔸(S)` with
  `λ_𝔸(θ(J(⊗ f_v))) = ∑_{η ∈ H̃_{*,𝔸}(S)\H̃_𝔸(S)} c_S(η) ∏_{v ∈ S} ⟨λ_{η_v}, f_v⟩` for `f` spherical
  outside `S`. It then uses `⟨λ_η, v_{0,v}⟩ = 0` for `η ∉ H̃_{*,v}` to make the `c_S` compatible.
- **The Corrections.** The Corrections (p. 419) say that this vanishing is false. For `v ∉ S`
  with `|n|_v = 1` and `ω_{*,v}` trivial on `H̃_{*,v} ∩ K*_v`, Theorem I.4.2 and Proposition I.2.4
  give `∑_{η_v} c_{S∪{v}}(η × η_v) ⟨λ_{η_v}, v_{0,v}⟩ = c_{S∪{v}}(η × 1)(1 - q_v⁻¹) ⋯ (1 - q_v^{-r}) / (1 - q_v⁻¹)^r`.
  The Corrections set `c(η) = lim_S c_S(η) T(S)`, which stabilizes, and restate the theorem as
  `∫ ē(n) θ(n, f₀) dn = lim_S ∑_{η ∈ H̃_{*,𝔸}(S)\H̃_𝔸(S)} c(η) T(S)⁻¹ ∏_{v ∈ S} ⟨λ_{η_v}, f_{*,v}⟩`.
  This module states the limit formula of this corrected form. The ratio `(1 - q⁻¹) ⋯ (1 - q^{-r}) / (1 - q⁻¹)^r` equals
  `∏_{k=1}^{r} (1 + q⁻¹ + ⋯ + q^{-(k-1)})`, the factor of `v` in `T(S)`.
- **The Whittaker functional.** On p. 118 `e(n) = e₀(∑ n_{i,i+1})` with `e₀` a nontrivial
  character of `𝔸_K` trivial on `K`, and `λ_𝔸(θ(f₀)) = ∫_{N*_{+,k}\N*_{+,𝔸}} θ(n, f₀) ē(n) dn`.
  On p. 109 the additive measure is self-dual for `e₀` and has `meas(K \ 𝔸_K) = 1`. Since `N(K)`
  has covolume `1` for the product measure, `dn` is the Haar probability measure of
  `N(K) \ N(𝔸_K)`, as in `borelWhittakerCoefficient`. A Haar measure on `𝔸_K` with
  `meas(𝔸_K / K) = 1` is unique, and it is the measure self-dual for any nontrivial character
  trivial on `K`. So the hypothesis `IsCovolumeOneAdeleHaar μ` fixes KP's measure.
- **The local integrals.** The functional of p. 74 is
  `⟨λ_η, f⟩ = ∫_{N₊^*} ē(n) f(η w₀⁻¹ n) dn`, and p. 120 writes the same integral with `w₀`.
  `σ` is a homomorphism and `P_{w₀}² = 1`, so `σ(P_{w₀})⁻¹ = σ(P_{w₀})`. Let `S` contain:
  the archimedean places; the places with `|n|_v < 1`; the places where `ψ_v` is ramified, `f` is
  not spherical, or `ω'` is not trivial on `H̃_{*,v} ∩ K*_v`; the finitely many places outside a
  restricted family that represents `σ(P_{w₀})` with components in the lifted level; and the
  finitely many places where `H̃_{*,v}` does not contain the integral torus. Then for `η ∈ H̃_𝔸(S)` and `f = ⊗ f_v`, the integral `Λ_S(η, f)`
  factors as the product over `v ∈ S` of the local integrals `⟨λ_{η_v}, f_v⟩`. The factors at
  `v ∉ S` are `1`, because `f_v = v₀` is right invariant under `K*_v`, `v₀(1) = 1`, `ψ_v` is
  trivial on `𝒪_v` and `μ_v(𝒪_v) = 1`. The local measures here are the self-dual ones, whose
  product is `μ`. The local lifts of `w₀` in the source come from the section of §0.1. The
  components of `σ(P_{w₀})` at `v ∈ S` differ from them by elements of `μ_n` with a product
  independent of `η` and `f`. This multiplies `Λ_S` by one root of unity, which the function `C`
  absorbs. The archimedean factors are the Jacquet integrals of the archimedean principal series of
  §I.6.
- **Functions in `𝓕_*(ω_*)`.** The source states the theorem for `f_* = ⊗ f_{*,v}`, and the
  statement keeps this hypothesis. On p. 108 the space consists of the right `K̃_𝔸`-smooth
  functions: smooth along `K̃_{𝔸,∞}` and right invariant under an open subgroup of `K̃_{𝔸,f}`. The
  space `borelInducedFunctions` (continuous, `IsArchimedeanSmooth`, `HasFiniteLevel`) has the same
  conditions. A pure tensor `⊗ f_{*,v}` has `f_{*,v}` equal to the normalized spherical vector
  `v_{0,v}` for almost all `v`, so `f_{*,v} = 1` on the lift of `GL_r(𝒪_v)`; this is the condition
  on the functions `F v`. The statement says nothing about the functions that are not pure
  tensors.
- **The map `J`.** On p. 109 the source has `f₀(g) = ∑_{h ∈ H*_{n,k} Z*_k \ H*_k} f_*(hg)`, where
  `H*_k` is the image of the rational torus in the cover. This is the hypothesis relating `f₀` and
  `f`. The source also gives the inverse map. Since `J` is a bijection `𝓕_*(ω_*) → 𝓕₀(ω₀)`,
  quantifying over the pairs `(f₀, f)` covers every `f₀`.
- **The character `ω_*`.** On pp. 108–109, `ω_*` extends `ω` to `H̃_{*,𝔸}` with `ω_* = ω₀` on
  `(H*_k H̃_{n,𝔸} Z̃_𝔸) ∩ H̃_{*,𝔸}`, where `ω₀` extends `ω` trivially on `H*_k`. Let
  `h = σ(t) m` lie in this intersection, with `m ∈ H̃_{n,𝔸} Z̃_𝔸`. Then `σ(t) = h m⁻¹ ∈ H̃_{*,𝔸}`. So
  the condition is `ω_*(σ(t)) = 1` for `σ(t) ∈ H̃_{*,𝔸}` together with `ω_* = ω` on
  `H̃_{n,𝔸} Z̃_𝔸`, which is `IsKPStarCharacter`. The source's `ω_* μ_𝔸`, with `μ` as in Chapter I,
  is `ω' δ_B^{1/2}`.
- **The coefficient function.** The source asks `c ∈ U⁰(ω)`. The space `U(ω)` consists of the
  functions on `H̃_𝔸` with `c(ηh) = (ω_* μ_𝔸)(η)⁻¹ c(h)` for `η ∈ H̃_{*,𝔸}`, the law of `C`
  restricted to `H̃_𝔸`. `U⁰(ω)` is cut out by the relations `(*)` of p. 119, which involve the
  matrices `τ` of §I.3. The source derives them from the fact that the functional `λ_𝔸 ∘ θ ∘ J`
  factors through `I_{w₀}` (p. 119: "as J factors through `I_{w₀}` we have that `c_S` has to
  satisfy various relations"). The relations are homogeneous, so they pass from the `c_S` to the
  rescaled limit `c` of the Corrections. The statement asserts only the transformation law, so it
  is a consequence of Theorem II.2.2 and not the theorem itself: the conclusion `c ∈ U⁰(ω)` is
  weakened to `c ∈ U(ω)`. It does not assert `C ≠ 0`, which the source does not claim either
  (p. 120: "Note that we have not shown that `c ≠ 0`").
- **The constant in `θ`.** The residue `θ` of `KPExceptionalResidueProperties` divides by
  products of Tate-normalized completed L-functions. Kazhdan and Patterson's archimedean factors
  differ by `π` at complex places (`KPExceptionalResidueStatement`). So their `θ` is
  `π^{-r₂ r(r-1)/2}` times the `θ` here, `r₂` being the number of complex places of `K`, and the
  constant is absorbed in `C`.

## Sources

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
DOI 10.1007/BF02698770. Source `kazhdan-patterson-1984-metaplectic-forms`. PDF page = printed
page − 33.

- §I.3, printed p. 74 (PDF p. 41): the Jacquet integrals `λ_η`.
- §II.1, printed p. 108 (PDF p. 75): right `K̃_𝔸`-smooth functions, `𝓕₀(ω)`, the extension `ω_*`.
- §II.1, printed p. 109 (PDF p. 76): `𝓕_*(ω_*)`, the maps between `𝓕₀(ω₀)` and `𝓕_*(ω_*)`, pure
  tensors, the self-dual measure with `meas(K \ 𝔸_K) = 1`.
- §II.2, printed p. 118 (PDF p. 85): the character `e`, the functional `λ_𝔸`, the set `S`.
- §II.2, printed p. 119 (PDF p. 86): `V(S)`, `H̃_𝔸(S)`, `H̃_{*,𝔸}(S)`, the functions `c_S`, the
  relations `(*)`, `U(ω)` and `U⁰(ω)`.
- §II.2, printed p. 120 (PDF p. 87): Theorem II.2.2 and the remark on `c ≠ 0`.

D. A. Kazhdan and S. J. Patterson, *Corrections to: Metaplectic forms*, Publ. Math. IHÉS 62 (1985),
419, DOI 10.1007/BF02698809. Source `kazhdan-patterson-1985-corrections-metaplectic-forms`. One
page: the false vanishing, the factor `T(S)`, the corrected formula.
