# The product expansion of the rank-two Eisenstein Whittaker coefficient

This module states, for the adelic Kazhdan–Patterson cover of `GL₂` at `c = 0`, the expansion
of the Whittaker coefficient of the Eisenstein series, in its range of absolute convergence, as a
sum over the rational torus of products of local Jacquet integrals. The file states the theorem
and does not prove it.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), 35–142,
doi:10.1007/BF02698770; §II.2, printed p. 120, the "other formulation" of Theorem II.2.2 given
after the remark on that theorem, together with the definition of `Ψ*_f` on p. 121 and its
rank-two form in §II.3, pp. 129–130.

On p. 120 the source observes that, for `ω ∈ μ_𝔸 Ω⁰_+` and `f₀ ∈ 𝓕₀(Ω)`,

`∫_{N*_{+,k} \ N*_{+,𝔸}} ē(n) E(n, ω, f₀) dn = ∫_{N*_{+,k} \ N*_{+,𝔸}} ē(n) ∑_{γ ∈ B*_k \ G*_k} f₀(γ n) dn`,

that by the non-degeneracy of `e` and the Bruhat decomposition the right-hand side is
`∫_{N*_{+,𝔸}} ē(n) f₀(w₀ n) dn`, and that in terms of `f_* = ⊗_v f_{*,v}` this is

`∑_{η ∈ H*_{n,k} Z*_k \ H*_k} ∏_v ∫_{N*_{+,v}} ē_v(n) f_{*,v}(η w₀ n) dn`,

which it calls `Ψ*(ω, f_*)`. On p. 121, for a totally imaginary field, the archimedean factors
are separated from the finite ones in the definition of `Ψ*_f`. On pp. 129–130, in rank two at
`c = 0`, the source forms the right translates `f_h(g) = f(g h)` (p. 129) and writes the finite
expression as a sum over the cosets `H*_{n,k} / H*_k` of the archimedean weight times the product
over the finite places of the local integrals `∫ ē_v(n) f_{*,v}(η_v w₀ n) dn` (p. 130); the Library
writes that expression as `kpRankTwoFiniteWhittakerCoefficient`.

## Declarations

- `KPRankTwoEisensteinWhittakerProductAt D σ ε`: the expansion for a cocycle datum `D` of the
  rank-two adelic cover with coefficients `rootsOfUnity n K`, a rational lift `σ` with
  projection `AdelicGL.rational`, and a character `ε` of the roots of unity.
- `KPRankTwoEisensteinWhittakerProductStatement`: the expansion on the Hilbert-symbol cover
  `WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ 0 …` with its rational lift
  `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`, the cover and lift of
  `KPRankTwoWhittakerResidueStatement`, for every number field `K` (with the instance
  `CompactSpace (AdeleQuotient K)`) and every injective `ε`.

## The statement

The cover carries local topologies making the local extensions topological groups, the lifted
levels are open at almost all places, and the local projections are local homeomorphisms.
Fix:

- a family `U` of unipotent lifts; the Whittaker coefficient `borelWhittakerCoefficient U ψ`
  is taken along it;
- a nontrivial continuous character `ψ` of `𝔸_K` trivial on `K`; its local components are
  `ψ_v = ψ ∘ kpAdeleSingle v`;
- at every place `v`, a lift `u v` of the upper unipotent group `x ↦ [[1, x], [0, 1]]` into the
  local part `kpRankTwoWhittakerLocalUnipotent D U v` of the lift of `U`;
- at every place `v`, a lift `w₀ v` of the permutation matrix of `Fin.revPerm`, lying in the
  lifted level at almost all places;
- at every place `v`, an additive Haar measure `μ v` on `K_v`, with `μ v (𝒪_v) = 1` at almost all
  finite places;
- the local components `y γ` of the lifted rational diagonal: `D.coverMap (y γ) = σ(diag γ)`.

The conclusion is that there is a constant `κ ≠ 0`, depending only on these data, with the
following property. Let

- `S` be a finite set of finite places, and `H̃_{*,𝔸} = kpRankTwoWhittakerAdelicTorus D S` the
  restricted product of the local inducing tori `kpRankTwoWhittakerLocalTorus D S`;
- `ω` be a quasicharacter of `H̃_{n,𝔸} Z̃_𝔸 = kpPowerCenterPreimage D 0` as in
  `IsKPEisensteinCharacter` (continuous, equal to `ε` on the roots of unity, trivial on the
  lifted rational points), with real exponent `λ` (`IsKPEisensteinExponent`);
- `ω_*` be an extension of `ω` to `H̃_{*,𝔸}` as in `IsKPStarCharacter`;
- `f₀ ∈ 𝓕₀(ω) = kpEisensteinSections D 0 …` and `f ∈ 𝓕_*(ω_*)`, the functions
  `borelInducedFunctions` for `H̃_{*,𝔸}` and `ω_*`, with `f₀(g) = ∑'_t f(σ(t) g)` over the
  rational diagonal modulo `kpRationalPowerCenterTorus D 0 σ`, and `f` right invariant under the
  lifted levels away from a finite set `T` of places;
- `ν ∈ ℂ²` with `λ + Re ν - ρ` in the open dominant chamber (`IsKPEisensteinDominant`), the range
  of absolute convergence;
- `F` a factorization of the flat member `f_ν = flatBorelFamily p f ν` as a pure tensor of
  nonzero local functions: `F v ≠ 0` for every place `v`,
  `f_ν(D.coverMap x) = ∏ᶠ_v F v (x v)` for all `x` in the restricted product of the local covers,
  and `F v` equal to `1` on the lifted level for `v ∉ T`.

Then for every `x` in the restricted product of the local covers, two things hold. First, for
every rational diagonal element `γ` the product over the finite places of the local integrals
`J_v` below, taken at `η = y γ`, converges (`Multipliable`). Second, the Whittaker coefficient of
the Eisenstein series `kpEisensteinSeries D σ f₀_ν` of the flat member `f₀_ν` at `D.coverMap x` is

`κ · ∑'_q (∏_{w | ∞} J_w(q)) · ∏'_{v < ∞} J_v(q)`,

where `q` runs over the rational diagonal modulo `kpRationalPowerCenterTorus D 0 σ`, `η = y q.out`
and

`J_v(q) = kpRankTwoWhittakerLocalJacquetIntegral (u v) ψ_v (μ v) (F v) (η v) (w₀ v) (x v)
       = ∫_{K_v} ψ_v(-t) F v (η_v w₀_v u_v(t) x_v) dμ_v(t)`.

## Relation to the source

- The source states the identity for the inducing quasicharacter in the range of convergence;
  here the inducing data are fixed and the parameter enters through the flat families
  `flatBorelFamily p f₀ ν` and `flatBorelFamily p f ν`, the members of `𝓕₀` and `𝓕_*` at the
  twist of `ω` and `ω_*` by `ν`. The local factors are those of an arbitrary factorization of
  `f_ν` as a pure tensor, which the source writes `f_* = ⊗ f_{*,v}`.
- The local factors `F v` are required to be nonzero. If they are, then `f_ν ≠ 0`: at the
  restricted family whose component at each `v ∈ T` is a point where `F v` does not vanish and
  whose other components are `1`, the product `∏ᶠ_v F v (x v)` is not zero. Each `F v` is then,
  up to a nonzero constant, the function `g ↦ f_ν(D.coverMap x')`, where `x'` is a fixed family at
  which `f_ν ∘ D.coverMap` does not vanish with its component at `v` replaced by `g`; so the
  `J_v` are the Jacquet integrals of the local components of `f_ν`. Without the requirement the
  section `f = 0` would admit factorizations with `F w = 0` at one archimedean place `w` and with
  finite factors that are arbitrary off the lifted levels, for which the product over the finite
  places of the `J_v` need not converge.
- On p. 120 the source's sum runs over `H*_{n,k} Z*_k \ H*_k`, on p. 130 over the cosets
  `H*_{n,k} / H*_k`. The Library indexes the sum defining `f₀` and the expansion by the rational
  diagonal modulo `kpRationalPowerCenterTorus D 0 σ`, the subgroup `H*_{n,k} Z*_k` of rational
  diagonal matrices whose image under `σ` lies in `H̃_{n,𝔸} Z̃_𝔸`, as in
  `KPEisensteinWhittakerPlaceSetExpansionProperties` and `kpRankTwoFiniteWhittakerCoefficient`.
  Each class `q` is represented by `Quotient.out q`.
- No constant appears in the source's formula. Here the measures `μ v` and the lifts `w₀ v` and
  `u v` are arbitrary, and `borelWhittakerCoefficient` integrates against the Haar probability
  measure of `𝔸_K / K`. Comparing the restricted product of the local measures with the measure
  of the unfolded integral over `N(𝔸_K)`, and `σ(w₀)⁻¹` with the image of the family of local
  lifts `w₀ v` (they differ by a central root of unity, on which the genuine functions transform
  by `ε`), gives a nonzero constant `κ`. It does not depend on `S`, `ω`, `f₀`, `f`, `ν`, `F` or
  `x`.
- The identity is stated at every translate `D.coverMap x`, which the source obtains by applying
  it to the right translates `f_h`, `f_h(g) = f(g h)` (p. 129).
- The archimedean and the finite local factors are written as separate products, as in the
  passage from `Ψ*` to `Ψ*_f` on p. 121. The local inducing torus at an archimedean place `w` is
  the whole preimage of the diagonal torus, and `F w` transforms on the left under it by the
  component at `w` of the character `ω_* δ_B^{1/2} |·|^ν` by which `f_ν` transforms under
  `H̃_{*,𝔸}`. So each archimedean factor `J_w(q)` is the value of that component at `η_w` times
  the Jacquet integral at `η = 1`, which is the shape of the infinite weight of
  `kpRankTwoFiniteWhittakerCoefficient`.
- The convergence of the product over the finite places is part of the conclusion, so that the
  product can be handled as an Euler product.
