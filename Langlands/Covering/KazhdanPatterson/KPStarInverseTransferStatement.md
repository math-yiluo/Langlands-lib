# The inverse of the realization of `𝓕₀(ω)` through a maximal abelian subgroup

The module `Langlands.Covering.KazhdanPatterson.KPStarInverseTransferStatement` defines the sum
over the rational diagonal torus by which Kazhdan and Patterson (*Metaplectic forms*, printed
p. 109) pass from their second realization `𝓕_*` of the sections of the Eisenstein series back to
the first realization `𝓕₀`. It also states their two inversion formulas for the number field
cover of `GL_r(𝔸_K)` built from their Hilbert symbol. The module states the formulas and does not
prove them.

## Setting and notation

The setting is that of `KPFactorizableSectionsStatement` and `KPAdelicStoneVonNeumannStatement`.
There are restricted-product cocycle data `D` over the number field `K`, with coefficients `A`
killed by `n`, and a lift `σ : RationalGL K r →* D.cocycle.Extension` of the rational points
(`hσ`). There is a character `ε` of `A`, and a quasicharacter `ω` of
`H̃_{n,𝔸} Z̃_𝔸 = kpPowerCenterPreimage D c` with `IsKPEisensteinCharacter D c σ ε ω`. The
sections are `𝓕₀(ω) = kpEisensteinSections D c σ hOpen hπ hA hσ ω`. We also write:

- `H` for a family of local subgroups with `IsKPLocalMaximalAbelianFamily D H`;
- `H̃_{*,𝔸} = kpAdelicLocalProduct D H` for their restricted product, which contains
  `H̃_{n,𝔸} Z̃_𝔸` (`hc`) and lies in the torus preimage `H̃_𝔸 = kpAdelicTorusPreimage D` (`hT`);
- `ω' : H̃_{*,𝔸} →* ℂˣ` for a character with `IsKPStarCharacter D c σ H̃_{*,𝔸} hc ω ω'`, Kazhdan and
  Patterson's `ω_*`;
- `μ` for a probability measure on `kpStarQuotient D c σ H` that is invariant under `H̃_{*,𝔸}`
  (`SMulInvariantMeasure`). This quotient is `H̃_{*,𝔸} / (S ∩ H̃_{*,𝔸})` with
  `S = kpRationalPowerCenterSubgroup D c σ = H*_k H̃_{n,𝔸} Z̃_𝔸`, and carries its quotient
  topology and Borel sets.

The average `Φ f (g) = ∫ (ω'(h) δ_B^{1/2}(h))⁻¹ f(h g) dμ(h)` is
`kpSectionAverage (kpNumberFieldAdelicProjection D) H̃_{*,𝔸} S hB ω' μ f g`, where `hB` is the
inclusion of `H̃_{*,𝔸}` in the Borel preimage obtained from `hT`. The modulus factor
`δ_B^{1/2}(h)` is `borelHalfModulus`. Classes `q` of rational diagonal matrices act through
`σ (diagonalMatrixUnits K (Quotient.out q))`, written `σ(q)` below.

## Declarations

- `kpRationalStarTorus D σ H : Subgroup (Fin r → Kˣ)` is Kazhdan and Patterson's `H_{*,k}`. It
  consists of the rational diagonal matrices whose image under `σ` lies in `H̃_{*,𝔸}`. In Lean it
  is the preimage of `kpAdelicLocalProduct D H` under `σ ∘ diagonalMatrixUnits K`.
- `kpStarTransfer D σ H W g` is the sum `∑' q, W (σ(q) g)` over the classes
  `q ∈ (Fin r → Kˣ) ⧸ kpRationalStarTorus D σ H`, that is over `H_k / H_{*,k}`. It is the map
  `f_* ↦ f₀` of p. 109, regrouped as explained below:
  `f₀(g) = ∑_{h ∈ H_{*,k} \ H_k} f_*(h g)`. The sum is the Mathlib `tsum`.
  It is the honest sum when the family is summable, and `0` otherwise.
- `KPStarInverseTransferProperties D c hOpen hπ hA σ hσ ε` says the following. For every `ω` with
  `IsKPEisensteinCharacter`, every `H`, `hc`, `hT`, `ω'` and `μ` as above:
  1. for every `f ∈ 𝓕₀(ω)` and every point `g` of the cover, the family
     `q ↦ Φ f (σ(q) g)` over the classes `q ∈ H_k / H_{*,k}` has sum `f g` (`HasSum`). That is,
     `f = T (Φ f)` with an honest, unconditionally convergent sum;
  2. let `W` be a function on the cover with `W (h x) = ω'(h) δ_B^{1/2}(h) W x` for all
     `h ∈ H̃_{*,𝔸}` and all `x`. Suppose also that for every `x` only finitely many classes `q`
     have `W (σ(q) x) ≠ 0`. Then `Φ (kpStarTransfer D σ H W) x = W x` for every `x`, that is
     `Φ (T W) = W`.
- `KPStarInverseTransferStatement` asserts `KPStarInverseTransferProperties` for the
  Kazhdan–Patterson cover. That cover is built from their Hilbert symbol
  (`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), with parameter `c` and the rational lift
  `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`. The assertion holds for every injective
  `ε : μ_n(K) →* ℂˣ`, and for all topologies on the local covers that make them topological
  groups, with the lifted levels open at almost all places and the projections to `GL_r(K_v)`
  local homeomorphisms. The binders are those of `KPFactorizableSectionsStatement`.

## Mathematical content and provenance

Kazhdan and Patterson (printed p. 109) recall the inverse isomorphisms `𝓕₀(ω₀) ≃ 𝓕_*(ω_*)` of
§0.3. As printed, they are

`f_*(g) = ∫_{H̃_{n,𝔸} Z̃_𝔸 \ H̃_{*,𝔸}} (ω_* μ_𝔸)(h)⁻¹ f₀(h g) dh` and
`f₀(g) = ∑_{h ∈ H*_{n,k} Z*_k \ H*_k} f_*(h g)`.

Here `μ_𝔸` is the modulus character of Chapter I, `δ_B^{1/2}` (`borelHalfModulus`). The statement
uses a regrouped form of these maps. Write `Γ = H*_k` for the lifts of the rational diagonal
matrices, `Γ_* = Γ ∩ H̃_{*,𝔸}`, the lifts of `H_{*,k} = kpRationalStarTorus D σ H`, and
`Γ_n = H*_{n,k} Z*_k ⊆ Γ_*`. Recall that `ω_*` is trivial on `Γ_*` (`IsKPStarCharacter`) and
`μ_𝔸` is trivial on `Γ` by the product formula.

1. *The integral.* The integrand `h ↦ (ω_* μ_𝔸)(h)⁻¹ f₀(h g)` is invariant under `Γ_*`, since `f₀`
   is left invariant under `Γ`. Since `H̃_{n,𝔸} Z̃_𝔸 ≤ H̃_{*,𝔸}`, the modular law gives
   `H̃_{*,𝔸} ∩ H*_k H̃_{n,𝔸} Z̃_𝔸 = Γ_* H̃_{n,𝔸} Z̃_𝔸`. So the integral descends to the compact
   group `kpStarQuotient D c σ H = H̃_{*,𝔸} / (H̃_{*,𝔸} ∩ H*_k H̃_{n,𝔸} Z̃_𝔸)`. The image of `dh`
   there is an invariant measure of the same total mass `m`. Hence the printed `f_*` is
   `m · Φ f₀`, with `Φ` formed with the invariant probability measure `μ`.
2. *The sum.* The summand `h ↦ f_*(h g)` is constant on the cosets of `Γ_*`, since
   `f_*(γ x) = ω_*(γ) μ_𝔸(γ) f_*(x) = f_*(x)` for `γ ∈ Γ_*`. The index `N = [Γ_* : Γ_n]` is
   finite. In the Library, `H*_{n,k} Z*_k` is `kpRationalPowerCenterTorus D c σ`, the rational
   diagonal matrices whose lifts lie in `H̃_{n,𝔸} Z̃_𝔸`; so `Γ_n = Γ ∩ H̃_{n,𝔸} Z̃_𝔸`, and since
   `H̃_{n,𝔸} Z̃_𝔸 ≤ H̃_{*,𝔸}` also `Γ_n = Γ_* ∩ H̃_{n,𝔸} Z̃_𝔸`. With the modular law of step 1,
   `Γ_* / Γ_n ≅ Γ_* H̃_{n,𝔸} Z̃_𝔸 / H̃_{n,𝔸} Z̃_𝔸 = ((H*_k H̃_{n,𝔸} Z̃_𝔸) ∩ H̃_{*,𝔸}) / H̃_{n,𝔸} Z̃_𝔸`,
   which Kazhdan and Patterson note is finite (printed pp. 108–109) when they extend `ω₀` to
   `ω_*`. So the printed sum is `N · ∑_{h ∈ Γ_* \ Γ} f_*(h g) = N · T f_* (g)`.
3. *The normalization.* By 1 and 2, the printed formulas give `f₀ = N m · T (Φ f₀)`. That the
   printed maps are mutually inverse fixes the product `N m = 1`; by itself it would permit
   reciprocal rescalings of the two individual maps. With `N m = 1`, the probability average `Φ`
   and the regrouped sum `T` are mutually inverse. The argument for clause 2 below confirms this
   normalization directly.

Clause 1 is the formula for `f₀` applied to `f_* = Φ f₀`, that is `T ∘ Φ = id` on `𝓕₀(ω)`. Clause 2
is `Φ ∘ T = id`. It is stated for every function with the left transformation law of `𝓕_*` whose
transfer sum is finite at every point.

**Clause 1.** The sum is finite at every `g`. Fix `g` and a finite set `S_g` of places containing
the archimedean places and the finite places that are not tame (`|n|_v ≠ 1`). Enlarge it so
that, at every `v ∉ S_g`: `g_v` is integral; `f` is invariant under the lifted level `K̃_v`; the
local subgroup `H v` contains the lifted integral diagonal group `H̃_v ∩ K̃_v`; and the inducing
data are unramified and normalized, that is, `ω'` is trivial on `H v ∩ K̃_v`. Each condition
fails at only finitely many places: for `g`, for the level of `f`, for the family `H`
(`IsKPLocalMaximalAbelianFamily` asks the containment at almost all places) and, by continuity,
for `ω'`.

At such a place `H v` is the canonical tame subgroup `H̃_{n,v} Z̃_v (H̃_v ∩ K̃_v)` of printed
p. 59. Here `H̃_{n,v} Z̃_v` is the local preimage of the power center (`kpLocalPowerCenterPreimage`,
module `Langlands.Covering.KazhdanPatterson.KPTorusTameCentralizer`). It is the center of the
covered torus, and Kazhdan and Patterson (p. 57) distinguish it from the smaller `H̃_{n,v}`, the
preimage of the matrices with `n`-th power entries. Indeed `H v` is commutative and contains
`H̃_v ∩ K̃_v`, so it lies in the centralizer of `H̃_v ∩ K̃_v`. For the Kazhdan–Patterson cover this
centralizer lies in `H̃_{n,v} Z̃_v (H̃_v ∩ K̃_v)` (`kpLocalTameTorus_decomposition_of_commutes`,
same module). That product is commutative, a central subgroup times a commutative one, so the
maximality of `H v` gives equality. Write `H_{*,v}` for its image in the diagonal torus `T_v`.

Fix `v ∉ S_g` and the components of a point away from `v`. As a function of the `v`-component,
`Φ f` is left invariant under the lifted unipotent radical, transforms under `H v` by
`ω' δ_B^{1/2}`, and is right invariant under `K̃_v`. Under the canonical and unramified
hypotheses above, such a function is a multiple of the canonical spherical vector, which is
supported on `N_v H_{*,v} K_v` (Lemma I.1.3, printed pp. 59–60, applied to this subgroup). These
hypotheses are needed. For a torus element `t` outside `H_{*,v}`, the translate
`x ↦ f_can(t x)` of the canonical vector is still right `K̃_v`-invariant, but under `H v` it
transforms by the inducing character twisted by the commutator with `t`, and it does not vanish
at `t⁻¹`.
So `Φ f (σ(q) g) ≠ 0` forces `q ∈ H_{*,v}` at every `v ∉ S_g`. These `q` form a group `G_g`.
Reduction at the places of `S_g` maps `G_g` to `∏_{v ∈ S_g} T_v / H_{*,v}`, with `T_v` the
diagonal torus of `GL_r(K_v)` and `H_{*,v}` the image of `H v`. The kernel is `H_{*,k}`. Each
factor is finite: `H v` is maximal commutative, so it contains the central lifts of the matrices
with `n`-th power entries, and `K_v^× / (K_v^×)^n` is finite. So only finitely many classes in
`H_k / H_{*,k}` remain. The value of the sum is the unfolding of the Stone–von Neumann comparison
of §0.3 (pp. 53–56) on the torus. For the torus cover this comparison is
`KPAdelicStoneVonNeumannStatement`.

**Clause 2.** Here `σ(q)` and `h ∈ H̃_{*,𝔸}` commute up to a coefficient `ζ(q, h) ∈ A`. Since
`H̃_{*,𝔸}` contains the coefficients and `ω'` extends `ε` on them, the law of `W` gives
`(ω'(h) δ_B^{1/2}(h))⁻¹ W(σ(q) h x) = ε(ζ(q, h)) W(σ(q) x)`. The integrand of `Φ (T W)(x)` is
therefore the finite sum `∑_q ε(ζ(q, h)) W(σ(q) x)`, whose terms are characters of the compact
group `kpStarQuotient D c σ H` in `h`. The character is trivial exactly when `σ(q)` commutes with
`H̃_{*,𝔸}`, that is, by maximality of the local subgroups and injectivity of `ε`, when
`q ∈ H_{*,k}`. Integrating against the invariant probability measure keeps only the class of the
identity, and gives `W x`.

The statement's form, a `HasSum` over the quotient by `kpRationalStarTorus` with representatives
`Quotient.out q`, makes the summands independent of representatives only through the laws of the
functions involved. For `f ∈ 𝓕₀(ω)`, `Φ f` has the law of `𝓕_*` and `ω'` is trivial on
`σ(H_{*,k})` (`IsKPStarCharacter`). The left `δ_B^{1/2}`-factor is trivial on rational diagonal
matrices by the product formula.

## Sources

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
  DOI 10.1007/BF02698770. Source `kazhdan-patterson-1984-metaplectic-forms`. PDF page = printed
  page − 33. The Stone–von Neumann comparison, §0.3, printed pp. 53–56 (PDF pp. 20–23);
  the subgroups `H̃_n` and `H̃_n Z̃`, printed p. 57 (PDF p. 24); the canonical tame subgroup,
  Lemma I.1.3 and the canonical spherical vector, printed pp. 59–60 (PDF pp. 26–27); the
  subgroups `H*_k H̃_{n,𝔸} Z̃_𝔸` and `H̃_{*,𝔸}`, the character `ω_*` and the inverse isomorphisms
  between `𝓕₀(ω₀)` and `𝓕_*(ω_*)`, printed pp. 107–109 (PDF pp. 74–76).
