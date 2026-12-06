# The Whittaker coefficients of the Eisenstein series of Kazhdan and Patterson

The module `Langlands.Covering.KazhdanPatterson.KPEisensteinWhittakerStatement` states the
unfolding of the Whittaker coefficient of the Eisenstein series of Kazhdan and Patterson in the
range of absolute convergence (§II.2, p. 120):

    ∫_{N(K) \ N(𝔸_K)} E(n, f₀) ψ̄(n) dn = ∫_{N(𝔸_K)} f₀(w₀ n) ψ̄(n) dn,

where `ψ̄(n) = ψ(∑ᵢ n_{i,i+1})⁻¹`. The module states the identity and does not prove it.

## The statement

`KPEisensteinWhittakerUnfolding` quantifies over the data of `KPEisensteinAbsoluteConvergence`:

- a number field `K` with `𝔸_K / K` compact;
- `n ≥ 1`, `r`, and a finite commutative coefficient group `A` killed by `n`;
- restricted product data `D` over the tame linear levels, with the topologies of the local covers,
  open lifted levels at almost all places and local homeomorphic projections;
- a lift `σ` of `GL_r(K)`;
- a character `ε` of `A`;
- a quasicharacter `ω` of `kpPowerCenterPreimage D c` (`H̃_{n,𝔸} Z̃_𝔸`) with
  `IsKPEisensteinCharacter` and real exponent `l` (`IsKPEisensteinExponent`), with
  `IsKPEisensteinDominant l`, so that `λ - ρ` lies in the open dominant Weyl chamber.

It adds a Haar measure `μ` on `𝔸_K` with `IsCovolumeOneAdeleHaar μ` and a continuous character `ψ`
of `𝔸_K` that is trivial on `K` and not trivial. For every `f ∈ kpEisensteinSections … ω` it
asserts:

1. the function `Y ↦ f(σ(P_{w₀})⁻¹ ñ(Y))` is integrable for the product of copies of `μ`. Here `Y`
   runs over the coordinates of `N(𝔸_K)` (the entries `i < j`), and
   `ñ(Y) = borelUnipotentLift U (weylInversionMatrix w₀ Y)` for the unipotent lift family
   `U = kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ`. `P_{w₀}` is the permutation matrix of
   `w₀ = Fin.revPerm`;
2. `borelWhittakerCoefficient U ψ (kpEisensteinSeries D σ f) 1` equals
   `kpPlaceSetWhittakerIntegral U μ ψ Set.univ f 1`, the integral
   `∫ f(σ(P_{w₀})⁻¹ ñ(Y)) ψ̄(∑ᵢ Y_{i,i+1}) dY` over all of `N(𝔸_K)`.

`borelWhittakerCoefficient` is the Whittaker coefficient for the Haar probability measure on
`N(K) \ N(𝔸_K)`. Because `μ` gives `𝔸_K / K` volume `1`, the product measure on `N(𝔸_K)` gives the
lattice `N(K)` covolume `1`. The two sides therefore use the measures of Kazhdan and Patterson.

## Relation to Kazhdan and Patterson

- **The identity.** On p. 120, for `ω ∈ μ_𝔸 Ω⁰_+` and `f₀ ∈ 𝓕₀(Ω)`, the source writes
  `∫_{N*_{+,k}\N*_{+,𝔸}} ē(n) E(n, ω, f₀) dn = ∫_{N*_{+,k}\N*_{+,𝔸}} ē(n) ∑_{γ ∈ B*_k\G*_k} f₀(γn) dn`
  and continues: "Using the non-degeneracy of `e` and the Bruhat decomposition the right-hand side
  can be written as `∫_{N*_{+,𝔸}} ē(n) f₀(w₀ n) dn`." The statement is this identity in the range
  where the Eisenstein series converges absolutely (p. 109).
- **The character.** On p. 118, `e(n) = e₀(∑_{1 ≤ i < r} n_{i,i+1})` for a nontrivial character
  `e₀` of `𝔸_K` trivial on `K`. This is `ψ(simpleRootEntrySum ·)`.
- **The lift of `w₀`.** `σ` is a homomorphism and `P_{w₀}² = 1`, so `σ(P_{w₀})⁻¹ = σ(P_{w₀})`. The
  integrand is the source's `f₀(w₀ n)` with `w₀` lifted by `σ`, as in the Bruhat decomposition of
  `GL_r(K)`.
- **The measures.** On p. 109 the additive measure is self-dual for `e₀` and gives `K \ 𝔸_K`
  volume `1`. A Haar measure on `𝔸_K` with `meas(𝔸_K / K) = 1` is unique, so
  `IsCovolumeOneAdeleHaar μ` fixes it.
- **The argument in the source.** The Eisenstein series is the sum over `B(K) \ GL_r(K)`, and the
  sections are left invariant under `σ(B(K))` (`KPEisensteinSectionsBorelInvariance`). The Bruhat
  decomposition splits the sum into the cells `B(K) w N(K)`. For `w ≠ w₀` some simple root `α` has
  `wα > 0`. The integral over the root group of `α` then factors out `∫_{𝔸_K/K} ψ̄(t) dt = 0`. The
  cell of `w₀` is `B(K) \ B(K) w₀ N(K) ≅ N(K)`, and it unfolds `N(K) \ N(𝔸_K)` to `N(𝔸_K)`. The
  absolute convergence of the series, uniform on the compact set `N(K) \ N(𝔸_K)`
  (`KPEisensteinAbsoluteConvergence`), justifies exchanging the sum and the integral.
- **Generality.** The source works on its cover. The statement takes every restricted product
  cover with finite coefficients and lift `σ`, as `KPEisensteinAbsoluteConvergence` does.
- **The second display.** The source then writes the integral as
  `∑_{η ∈ H*_{n,k} Z*_k \ H*_k} ∏_v ∫_{N*_{+,v}} ē_v(n) f_{*,v}(η w₀ n) dn` for `f_* = ⊗ f_{*,v}`
  and calls it `Ψ*(ω, f_*)`. That expansion is not part of this statement.

## Sources

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
DOI 10.1007/BF02698770. Source `kazhdan-patterson-1984-metaplectic-forms`. PDF page = printed
page − 33.

- §II.1, printed p. 109 (PDF p. 76): the Eisenstein series, its absolute convergence for
  `σ(ω) - ρ` dominant, and the self-dual measure with `meas(K \ 𝔸_K) = 1`.
- §II.2, printed p. 118 (PDF p. 85): the character `e` on `N*_{+,𝔸}`.
- §II.2, printed p. 120 (PDF p. 87): the unfolding of the Whittaker coefficient of
  `E(·, ω, f₀)` and the function `Ψ*(ω, f_*)`.
