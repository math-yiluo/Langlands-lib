# Intrinsic continuation of a relative Eisenstein series

Let `fam` be a standard parabolic family of `G`, `I ≤ J` standard indices and
`t : NestedLeviParabolic fam I J` nested Levi parabolic data. Let `K` be a
subgroup of `G(𝔸)` with `hK : IsIwasawaCompact (t.inclusion ≫ fam.p J) K`, that
is, `K` is compact and Iwasawa for the parabolic of `I` (whose embedding into `G`
is `t.inclusion ≫ fam.p J = fam.p I`); `hK` is a parameter of the statement, used
to form the parameter twists of `ψ`. Fix a matrix representation `rho` of `G` and
smoothness `hsG` of `G` of some relative dimension `d`. The Levi `M_J`
carries the intrinsic standard family, in which `I` defines a standard parabolic
`P'`; `t.intrinsicPresentation h` presents the nested data through `P'`.

## Definitions

- `intrinsicRootPresentation` is the root presentation of `P'` in the intrinsic
  standard family.
- `IsIntrinsicRegularParameter R λ`, for a complex parameter `λ` of the parabolic
  of `I`: the restriction of `λ` to `P'` is regular with constant `R` for this
  root presentation.

## Statement

`IntrinsicRelativeEisensteinStatement` has the following hypotheses.

- The Library statements `EisensteinImaginaryContinuationStatement` and
  `EisensteinUniformTemperednessStatement`.
- `K` is Iwasawa compact for the minimal parabolic, maximal compact in `G(𝔸)`, with
  maximal compact trace on every standard Levi; `rho` is a closed embedding.
- `ψ` is a square-integrable inducing form on the parabolic of `I` for `K`.

The conclusion gives a family `S` of functions on `G(𝔸)` indexed by the complex
parameters of the parabolic of `I`, and a set `D` of such parameters, with:

1. `D` contains every imaginary parameter, and for each `g` the function
   `λ ↦ S λ g` is meromorphic in linear coordinates with domain of holomorphy `D`;
2. there is `R` such that for every `λ` with `IsIntrinsicRegularParameter R λ`,
   `S λ` is the relative Eisenstein series `t.relativeEisensteinSeries` of the
   twist of `ψ` by `λ`, and this relative series is summable;
3. for every real linear map `f` from a coordinate space to the real parameters
   of the parabolic of `I`, every compact set `C` of coordinates, every Siegel
   algebraic setup `T₀ ⟶ T` of `G`, every threshold `t₀` and every compact
   `Ω ⊆ G(𝔸)`, there are `m` and `B` such that
   \(\|S(i f(x))(z b w)\| \le B\,\delta(b)^{1/2}\,\sigma(z b w)^m\) for all `x ∈ C`,
   `z` in the canonical positive split centre, `b` in the weak simple-root chamber
   of threshold `t₀` and `w ∈ Ω`, where `δ` is the Siegel modulus and `σ` the
   logarithmic height of `rho`.

## Proof

`intrinsicRelativeEisenstein` first obtains from `intrinsicNormalizedLeviSliceL2`
that every normalized Levi slice of `ψ` is a square-integrable inducing form on
`P'`. The trace of `K` on `M_J` is Iwasawa compact for `P'`
(`intrinsicPresentation_isIwasawaCompact`), and `K` is Iwasawa compact for the
parabolic of `J` (`isIwasawaCompact_of_bot`). The invariance of `ψ` under the rational points of the parabolic of `I` and
under the adelic points of the radical of the parabolic of `J`
(`radical_le_of_le`) are the remaining hypotheses of
`relativeEisensteinContinuation`, which gives `S`, `D`, conclusions 1 and 2, and
the evaluation formula of `S` on `U_J(𝔸) M_J(𝔸) K` by finitely many continued
Eisenstein series of the Levi.

For conclusion 3, `exists_leviSiegelAlgebraicSetup` provides a Siegel setup of the
Levi; `finiteContinuationSiegelBound` applies the uniform temperedness statement
to those Eisenstein series of the Levi at the restricted imaginary parameters
(`ambientParabolicHom_imaginaryParameter`); and `relativeEisensteinSiegelBound`
transfers the bound to `S` through the evaluation formula.

## Source

P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023) 109107:
(4.1), §4.1, p. 16, characterizes the relative Eisenstein series `E^Q_P` through
Eisenstein series of `M_Q` and states their analyticity on the imaginary axis;
Proposition 4.1, §4.2, p. 17, is the uniform bound on Siegel sets, whose proof
refers to (4.1) and (4.2). This file proves neither of the two Library statements
it takes as hypotheses.
