# Continuing relative Eisenstein series by the target Levi

## Statement

Let `t : NestedLeviParabolic fam J₁ J` be nested Levi parabolic data for standard
indices `J₁ ≤ J`: `t.P` is the parabolic `P_{J₁} ∩ M_J` of the Levi `M = M_J`.
Fix compact subgroups `K` of `G(𝔸)` and `K_M` of `M(𝔸)`, with `K` Iwasawa for
`P_{J₁}` and for `P_J` and `K_M` Iwasawa for `t.P`, a root presentation `r` of
`t.P`, and a matrix representation `rho` of `G`.
`RelativeEisensteinContinuationStatement` has the following hypotheses.

- The Library statement `EisensteinImaginaryContinuationStatement` (continuation
  of Eisenstein series of square-integrable inducing forms to a domain containing
  the imaginary axis).
- `K` is maximal compact in `G(𝔸)`, `K_M` is maximal compact in `M(𝔸)`, the image
  of `K_M` in `G(𝔸)` lies in `K`, and the restriction of `rho` to `M` is a closed
  embedding.
- `ψ` is a function on `G(𝔸)` that is adelically smooth, finite under the
  infinite part of `K`, left invariant under the rational points of `P_{J₁}`, and
  left invariant under the adelic points of the unipotent radical `U_J`.
- For every `k ∈ K`, the normalized Levi slice `m ↦ normalizedLeviValue ψ m k` is
  a square-integrable inducing form on `t.P` for `K_M`
  (`IsSquareIntegrableInducedForm`).

The conclusion gives

- finitely many square-integrable inducing forms `v_i` on `t.P` with continued
  Eisenstein series `Fv_i` on `M(𝔸)` (`IsEisensteinContinuation`, with a domain of
  holomorphy `Dv` containing the imaginary parameters of `t.P`),
- coefficient functions `C_i` on `K`, continuous in `k`,
- a family `S` of functions on `G(𝔸)` indexed by the complex parameters of
  `P_{J₁}` and a set `D` of such parameters containing every imaginary parameter,
  such that for each `g` the scalar function `λ ↦ S λ g` is meromorphic in linear
  coordinates with domain of holomorphy `D`,

with two properties. First, for every `λ ∈ D`, `u ∈ U_J(𝔸)`, `m ∈ M(𝔸)` and
`k ∈ K`,

\[
S_\lambda(u\,m\,k) \;=\; \delta_{P_J}^{1/2}(m)\,\sum_i C_i(k)\,Fv_i(\pi\lambda)(m),
\]

where `π` is the restriction of parameters from `P_{J₁}` to `t.P` and
\(\delta_{P_J}^{1/2}\) is the half-modulus character of `P_J`. Second, there is `R`
such that whenever `πλ` is regular with constant `R`, the function `S λ` equals
the relative Eisenstein series `t.relativeEisensteinSeries` of the twist of `ψ` by
`λ`, and that relative series is summable (`t.HasSummableRelativeSeries`).

## Proof

The normalized slices of `ψ` span a finite-dimensional space; a basis `v_i` is
chosen among actual slices, with coordinate functions `C_i` continuous on `K`
(`normalizedLeviSliceBasis`). The hypothesis continues the Eisenstein series
of each `v_i` on `M`. These continuations are pulled back along `π`, which is
surjective (`parameterRestrict_ambientParabolicHom_surjective`), using the
pullback of scalar meromorphy along a surjective linear map
(`surjectiveMeromorphicParameterPullback`). For an ambient point, an Iwasawa decomposition
`g = u m k` for `P_J` (`exists_leviCompactDecomposition`) defines `S λ g` by the
displayed formula at one chosen decomposition.

On the regular chamber the Eisenstein series of the `v_i` are given by their
summable defining series, which combine into the series of the whole normalized
slice. The comparison of the relative series of `G` with the Eisenstein series of
the Levi (`relativeEisensteinLeviComparison`) transfers the equality and the
summability to the relative series through the bijection of rational cosets. The
outer radical is removed term by term because the rational points of `P_J`
normalize it (`relativeTerm_mul_outerRadical`). The scalar identity theorem for
the regular chamber then gives the displayed formula on all of `D` at every
decomposition, not only the chosen one.

## Source

P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023) 109107,
§4.1, p. 16: (4.1) characterizes `E^Q_P(·, φ, λ)` by
`E^Q_P(·, φ, λ)_{M_Q, k} = E_{P ∩ M_Q}(·, φ_{M_Q, k}, λ)` for `k ∈ K`, and the text
after (4.1) states that these series are analytic on the imaginary axis. The Lean
statement is this characterization for the Library's relative series, with the
continuation of the Eisenstein series of the Levi taken as the hypothesis
`EisensteinImaginaryContinuationStatement`; this file does not prove that
hypothesis.
