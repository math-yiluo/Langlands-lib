# Siegel bounds for relative Eisenstein continuations

Let `fam` be a standard parabolic family of `G`, `J` a standard index with
parabolic `P`, Levi `M` and unipotent radical `U`, and `K` a subgroup of `G(𝔸)`.
Fix a matrix representation `rho` of `G`, with
logarithmic heights `σ_G` on `G(𝔸)` and `σ_M` on `M(𝔸)` (for the restriction of
`rho`), and Siegel positive tori `T₀ ⟶ T` for `G` and `T₁ ⟶ T` for `M`, with
Siegel moduli `δ_G`, `δ_M`.

## Statement

`RelativeEisensteinSiegelBoundStatement` has the following hypotheses.

- `rho` is a closed embedding; the two torus homomorphisms are parts of Siegel
  algebraic setups for `G` and for `M` (with the torus `T` and the same
  cocharacter).
- `X` is any type of parameters and `D` a subset; `S x` is a function on `G(𝔸)`
  and `E i x`, for `i` in a finite index set, a function on `M(𝔸)`; `c i` are
  functions on `K`, continuous in `k`.
- Evaluation formula: for `x ∈ D`, `u ∈ U(𝔸)`, `y ∈ M(𝔸)` and `k ∈ K`,
  \(S_x(u\,y\,k) = \delta_P^{1/2}(y)\sum_i c_i(k)\,E_{i,x}(y)\), with
  \(\delta_P^{1/2}\) the half modulus `fam.halfModulus J`.
- Levi bound, for a threshold `t` and a degree `m`: for every compact set `Y` of
  `M(𝔸)` there is `B` with
  \(\|E_{i,x}(z\,b\,y)\| \le B\,\delta_M(b)^{1/2}\,\sigma_M(z b y)^m\) for all `i`,
  `x ∈ D`, `z` in the canonical positive split centre of `M`, `b` in the weak
  simple-root chamber of `M` of threshold `t` and `y ∈ Y`.

The conclusion: for every compact set `Ω` of `G(𝔸)` there is `B` with

\[
\|S_x(z\,a\,w)\| \le B\,\delta_G(a)^{1/2}\,\sigma_G(z a w)^m
\]

for all `x ∈ D`, `z` in the canonical positive split centre of `G`, `a` in the
weak simple-root chamber of `G` of the same threshold `t`, and `w ∈ Ω`. The
degree `m` is the same as in the Levi bound.

The statement places no condition on `K`. The theorem
`relativeEisensteinSiegelBound` proves it for every `K` that is Iwasawa compact for
`P` (`IsIwasawaCompact (fam.p J) K`: `K` is compact and `P(𝔸) K = G(𝔸)`).

## Further theorems of this file

- `exists_compact_leviFactors`: if `K` is Iwasawa compact for `P`, then for a
  compact `Ω ⊆ G(𝔸)` there is a compact
  `Y ⊆ M(𝔸)` such that every `w ∈ Ω` has some `y ∈ Y` and `k ∈ K` with, for every
  `s ∈ M(𝔸)`, `s w = u (s y) k` for some `u ∈ U(𝔸)`.
- `finiteContinuationSiegelBound`: assuming the Library statement
  `EisensteinUniformTemperednessStatement`, finitely many continued Eisenstein
  series `E i` on `M(𝔸)` of square-integrable inducing forms on a parabolic of `M`
  (`IsEisensteinContinuation`), for a maximal compact subgroup of `M(𝔸)` that is
  Iwasawa compact for that parabolic, with the restriction of `rho` a closed
  embedding and with the torus homomorphism `T₁ ⟶ T` part of a Siegel algebraic
  setup for `M`, satisfy the Levi bound above at the imaginary parameters `i e(x)`, `x` in a
  compact set `C` of real coordinates mapped linearly by `e`: there is one degree
  `m` such that every compact `Y` has a constant `B`.

## Proof

For `exists_compact_leviFactors`: the set `Ω K` is compact, so its preimage in
`P(𝔸)` under the closed embedding of `P` is compact, and `Y` is the image of this
preimage under the Levi coordinate of `P(𝔸) = U(𝔸) M(𝔸)`. By the Iwasawa
decomposition every `w ∈ Ω` is `u₀ y k` with `y ∈ Y`. Since `M` normalizes `U`, a
Levi point `s` moves past the radical component: `s u₀ = u s`.

In `relativeEisensteinSiegelBound`, `nestedSiegelTorusCoordinates` writes `z a` as
the image of `s = z_M b` with `b` in the chamber of `M` and
\(\|\delta_P^{1/2}(s)\|\,\delta_M(b)^{1/2} = \delta_G(a)^{1/2}\). For `w ∈ Ω` the
factorization `s w = u (s y) k` and the evaluation formula give
\(S_x(z a w) = \delta_P^{1/2}(s)\,\delta_P^{1/2}(y)\sum_i c_i(k) E_{i,x}(s y)\). The
coefficients `c i` are bounded on the compact `K`, the half modulus is bounded on
the compact `Y`, and the Levi bound applies to `E i x (s y)`. The height on the
Levi is the ambient height of the image (`logHeight_levi`), and
`exists_adelicLogHeight_mul_le` bounds the height of `s y` by a constant times the
height of `z a w`: in `G(𝔸)` one has `s y = (z a w)(w⁻¹ y)`, and `w⁻¹ y` ranges
in the compact set `Ω⁻¹ Y`.

`finiteContinuationSiegelBound` applies the uniform temperedness statement to each
`E i` on the compact image of `C` in a coordinate chart of the real parameters.
It takes as common degree `m` the sum of the finitely many nonnegative degrees
`deg i`, and as common constant the sum of the absolute values of the constants;
since the logarithmic height is at least one (`one_le_adelicLogHeight`), each
power `σ^{deg i}` is dominated by `σ^m`.

## Source

P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023) 109107:
(4.1), §4.1, p. 16, expresses the relative Eisenstein series on `M_Q K` by
Eisenstein series of `M_Q`, and Proposition 4.1, §4.2, p. 17, is the uniform bound
on Siegel sets for Eisenstein series of square-integrable forms, whose proof
refers to (4.1) and (4.2). The transfer of the bound from the Levi to `G` through
(4.1) is implicit there; it is derived here from the Library's comparison of
Siegel torus coordinates.
