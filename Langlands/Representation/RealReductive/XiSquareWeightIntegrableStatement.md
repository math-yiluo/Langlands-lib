# Integrability of `Ξ² (1 + σ)^{-r}` on `⁰G`

Module `Langlands.Representation.RealReductive.XiSquareWeightIntegrableStatement`. It states
`Langlands.RealReductive.XiSquareWeightIntegrableStatement` and does not prove it.

## Statement

Let `R : RealReductiveGroup 𝔸 G` be a real reductive group with `⁰G = R.zeroGroup`.
The instance parameter `[BorelSpace R.zeroGroup]` requires `[MeasurableSpace R.zeroGroup]`
to be the Borel σ-algebra of the topology on `⁰G`.
For every choice `dI : R.IwasawaCoordinates` of Iwasawa coordinates and every Haar measure
`μ` on `⁰G` there is a real number `r₀` such that for every `r ≥ r₀` the function

`g ↦ Ξ(g)² (1 + σ(g))^{-r}`

is `μ`-integrable on `⁰G`. Here `Ξ = RealReductiveGroup.sphericalXi dI` is Harish-Chandra's
spherical function computed in the coordinates `dI`, and `σ = R.cartanLength` is the
length of the `𝔭`-coordinate in the Cartan decomposition, both restricted to `⁰G`.

The statement is about the weight alone. It has no inner-type hypothesis (`R.IsInnerType`):
neither the definitions of `Ξ` and `σ`, nor the source lemma cited below, nor the transfer
sketched below use it.

The exponent is stated as a threshold, so that the statement applies at every larger
exponent without a further argument. From a single exponent `r₀` with the integrability
property one gets all `r ≥ r₀` by domination, since `1 + σ ≥ 1` gives
`(1 + σ)^{-r} ≤ (1 + σ)^{-r₀}`.

## Sources and provenance

Provenance: derived. No source states this estimate on the scope of the statement, the
groups `⁰G` of all real reductive groups of the Library. The passage from the setting of
the source to that scope is part of what the statement asserts. This file does not carry
out that passage; it is sketched below with locators.

What the source proves, and in which setting:
- Harish-Chandra, *Discrete series for semisimple Lie groups II*, Acta Math. 116 (1966),
  Lemma 11, p. 16, with its proof on p. 17. The setting is that of §7, p. 15: `𝔤` is a
  reductive real Lie algebra with an involution `θ` whose form
  `Q(X) = −tr(ad X ad θ(X))` is positive definite on the derived algebra; `G` is a
  connected Lie group with Lie algebra `𝔤`; the analytic subgroup `K` attached to the
  `+1`-eigenspace `𝔨` is compact; and `(k, X) ↦ k exp X` is an analytic diffeomorphism
  of `K × 𝔭` onto `G`. The length is `σ(k exp X) = ‖X‖` for a Euclidean norm on `𝔭` that
  is `K`-invariant and for which `(ad Z)²` is symmetric (`Z ∈ 𝔭`). The function `Ξ` is
  the one attached to the analytic subgroup `K₁` of `𝔨 + 𝔠` (`𝔠` the centre of `𝔤`),
  defined in an earlier paper of Harish-Chandra that the 1966 paper cites ([4(q)], §16,
  with positivity from [4(q)], Lemma 31). Lemma 11 states: there is `r ≥ 0` with
  `∫_G Ξ(x)² (1 + σ(x))^{-r} dx < ∞`. Neither acceptability (assumed only from §17,
  p. 32, on) nor any condition on `Ad(G)` is assumed.
- The proof (p. 17). With `G₀` and `C_𝔭` the analytic subgroups of `𝔨 + 𝔭₁`
  (`𝔭₁ = 𝔭 ∩ [𝔤, 𝔤]`) and of `𝔠 ∩ 𝔭`, the relations `Ξ(yc) = Ξ(y)` and
  `σ(yc) ≥ max(σ(y), σ(c))` bound the integral by the product of
  `∫_{C_𝔭} (1 + σ(c))^{-r/2} dc` and `∫_{G₀} Ξ(y)² (1 + σ(y))^{-r/2} dy`; the first factor
  is finite for large `r`. This reduces the lemma to `𝔠 ∩ 𝔭 = 0`, and then, dividing by
  the centre, to semisimple `G`. There it rests on two results quoted from Harish-Chandra's
  earlier papers:
  - the integration formula for the decomposition `G = K A⁺ K` ([4(d)], Lemma 38):
    `∫_G Ξ(x)² (1 + σ(x))^{-r} dx = c₁ ∫_{A⁺} D(h) Ξ(h)² (1 + σ(h))^{-r} dh` with
    `D(exp H) = ∏_{α > 0} (e^{α(H)} − e^{−α(H)})^{m_α}`, `m_α` the multiplicity of the
    restricted root `α`;
  - the upper bound of `Ξ` ([4(j)], Theorem 3): `Ξ(h) ≤ c₂ e^{−ρ(log h)} (1 + σ(h))^d` on
    `A⁺`, with `ρ = ½ Σ_{α > 0} m_α α`.

  Since `D(h) ≤ e^{2ρ(log h)}`, the exponentials cancel exactly and the integral over `A⁺`
  is bounded by a multiple of `∫_{𝔞⁺} (1 + ‖H‖)^{2d − r} dH`, finite for `r` large.
- The Remark after the proof (p. 17) records that, when `𝔠 ∩ 𝔭 = 0`, the same argument
  gives `(1 + σ)^s Ξ ∈ L^p(G)` for `p > 2` and every real `s`.

The transfer to the scope of the statement (sketch):
- Components. Write `K = R.maximalCompact`. It lies in `⁰G` (the Library's
  `RealReductiveGroup.maximalCompact_le_zeroGroup`), and the Cartan decomposition of `⁰G`
  gives `⁰G = K (⁰G)⁰`. As `K` is a compact Lie group, the identity component `(⁰G)⁰` is
  an open subgroup of finite index, with coset representatives `k₁, …, k_N` in `K`. The
  restriction of `μ` to `(⁰G)⁰` is a Haar measure of `(⁰G)⁰`. The weight is bi-`K`-invariant:
  `Ξ` is left `K`-invariant as an average over `K`, and right `K`-invariant because the
  `A`-projection of the Iwasawa decomposition in `ANK` order is; `σ` is the length of the
  `𝔭`-coordinate for a `K`-invariant norm. Left invariance of `μ` therefore gives
  `∫_{⁰G} Ξ² (1 + σ)^{-r} dμ = N ∫_{(⁰G)⁰} Ξ² (1 + σ)^{-r} dμ`.
- The connected group. `(⁰G)⁰` is in the setting of the 1966 §7: its Lie algebra
  `⁰𝔤` is reductive, the Cartan involution `X ↦ −X†` restricts to it, the analytic subgroup
  of `𝔨` is the identity component of `K`, which is compact, and the Cartan decomposition
  of `G` restricts to a diffeomorphism of `K⁰ × (𝔭 ∩ ⁰𝔤)` onto `(⁰G)⁰`. Lemma 11 is
  applied to `(⁰G)⁰` in full, including the first reduction of its proof (p. 17): the
  centre of `⁰𝔤` may meet `𝔭` in a nonzero subspace, and the proof keeps the Euclidean
  central factor `C_𝔭`, whose integral `∫_{C_𝔭} (1 + σ(c))^{-r/2} dc` is finite for large
  `r`. Such a factor does occur. Let `G` be the group of invertible real monomial `2 × 2`
  matrices, with the transpose as involution, and `d(t) = diag(e^t, e^{-t})`. Conjugation
  by the swap matrix sends `d(t)` to its inverse, so every continuous character `χ` of `G`
  satisfies `χ(d(t)) = χ(d(t))^{-1}`, and `d(ℝ)` lies in `⁰G`. The identity component of
  `G` is the positive diagonal subgroup, and the determinant character cuts `(⁰G)⁰` down to
  `d(ℝ)`. Its Lie algebra `ℝ diag(1, −1)` is central in `⁰𝔤` and lies in `𝔭`.
- The length. The Library's `σ` is the norm of the `𝔭`-coordinate for the trace form
  `‖X‖² = tr(L_{X† X})` of the ambient algebra `𝔸`. On `(⁰G)⁰` the Cartan coordinates of
  `G` and of `(⁰G)⁰` agree. Any two norms on the finite-dimensional space `𝔭 ∩ ⁰𝔤` are
  equivalent, so `σ ≥ c σ_HC` for Harish-Chandra's length `σ_HC` and some `0 < c ≤ 1`, and
  then `(1 + σ)^{-r} ≤ c^{-r} (1 + σ_HC)^{-r}`. The integrability transfers with the same
  exponent.
- The spherical function. On `(⁰G)⁰` the Library's `Ξ` is Harish-Chandra's `Ξ` of
  `(⁰G)⁰`; this identification is part of the transfer. The Library's `Ξ(g)` is the
  integral over `K` of `exp ρ(H(kg))`, with `H` the logarithmic `A`-projection of the
  Iwasawa decomposition of `G` in `ANK` order. For `g ∈ ⁰G` the `N`- and `K`-components of
  `kg` lie in `⁰G`, hence so does its `A`-component, which therefore lies in
  `exp(𝔞 ∩ ⁰𝔤)`, and `ρ` vanishes on the split part of the centre. Splitting
  the integral over `K` along the cosets of `K⁰` and conjugating by the `k_i` turns it into
  the average of the spherical functions of `(⁰G)⁰` for the conjugated Iwasawa
  decompositions; these agree, since the spherical function of parameter zero does not
  depend on the choice of Iwasawa decomposition.
- Conclusion. Lemma 11 for `(⁰G)⁰` gives an exponent `r₀` with
  `∫_{(⁰G)⁰} Ξ² (1 + σ)^{-r₀} dμ < ∞`; the integrand is continuous, hence measurable; the
  first bullet gives integrability on `⁰G` at `r₀`, and domination gives every `r ≥ r₀`.

## Why the shell bounds do not give this statement

`Langlands.RealReductive.SphericalXiShellBoundsStatement` (module
`Langlands.Representation.RealReductive.SphericalXiShellBounds`) gives a countable
measurable cover `S_n` of `⁰G` with `μ(S_n) ≤ C_a e^{a n}` for every `a > 2` and
`Ξ ≤ D_b e^{−b n}` on `S_n` for every `0 < b < 1`. The two rates are stated with arbitrary
positive losses in the exponents. They bound `∫_{S_n} Ξ²` by `C_a D_b² e^{(a − 2b) n}` with
`a − 2b > 0`, so the sum over `n` diverges, and a polynomial factor `(1 + σ)^{-r}` cannot
make up an exponential loss (the statement does not relate `n` to `σ` in any case). The
rates suffice for `Ξ ∈ L^p(⁰G)` with `p > 2`, which is what
`sphericalXiLp_of_shellBounds` derives (`SphericalXiLpStatement`), the analogue of the
Remark on p. 17. The exponent `p = 2` with a polynomial weight needs the exact
cancellation `D(h) Ξ(h)² ≤ c₂² (1 + σ(h))^{2d}` of the proof of Lemma 11.

## Relation to the design note and to other statements

- Item S13.2 (b) of the design note `notes/representation/real-reductive-groups-design.md`,
  `DiscreteSeriesCoefficientCharacterPairingStatement`, compares a discrete series `π` with
  an irreducible tempered representation `τ` through integrals over `⁰G` of products
  `⟪x, π(g) y⟫ ⟪τ(g) u, v⟫` of `K`-finite coefficients. The first factor is bounded by
  `ν_s Ξ (1 + σ)^{-s}` for every `s` (`DiscreteSeriesCoefficientDecayStatement`, S6.7; the
  seminorm is `Langlands.HarishChandraSchwartz.nu`). The second is bounded by a multiple of
  `Ξ` (`IsTemperedXi`, which `TemperedLpXiStatement` relates to the `L^{2+ε}` form
  `IsTempered`). The product is then bounded by a multiple of `Ξ² (1 + σ)^{-s}`, and the
  present statement makes it integrable once `s ≥ r₀`. A bound of the second factor with an
  extra polynomial factor `(1 + σ)^e` would be absorbed in the same way, with `s ≥ r₀ + e`;
  the threshold form of the exponent serves this.
- `RegularOrbitalWeightIntegrableStatement` and `EllipticOrbitalWeightStatement` concern
  the weight `Ξ (1 + σ)^{-r}` integrated along conjugacy classes; the present statement
  integrates the square `Ξ²` over the whole group.
