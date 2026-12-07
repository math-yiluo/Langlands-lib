# Poles of the normalized operator for two square-integrable blocks (p-adic case)

Module `Langlands.Representation.NormalizedIntertwining.DiscretePairPoles`. It states
Lemma I.4 (i) of Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22
(1989) (`moeglin-waldspurger-1989-residual-spectrum`, printed p. 611; PDF page = printed
page − 603), for a non-archimedean field. The archimedean part (ii) of the lemma is not
stated here. The file states the lemma and contains no proof.

Let `F` be a \(p\)-adic field with its canonical topology, `ψ` a unitary additive character
of `F` and `ν` a Haar measure on `F` self-dual for `ψ`. All representations are smooth and
complex, with values in `SmoothRep.{0, uF, max uF uV}`. Write `π[x]` for the twist of `π` by
`|det|^x`, and `q` for the residue cardinality of `F`.

## Parameters of a square-integrable representation

MW §I.3 (printed p. 610) attach to an irreducible square-integrable representation `δ` of
`GL_n(F)` a parameter `(ρ, t)`. Here `ρ` is a unitary supercuspidal representation of some
`GL_d(F)`, and `t ≥ 0` is a half-integer with `(2t + 1)d = n`. Moreover `δ` is the unique
irreducible submodule of `ρ[t] × ρ[t − 1] × ⋯ × ρ[−t]`, that is, the irreducible head of
the segment `Δ = [ρ[−t], ρ[t]]`.

The statement takes these data as hypotheses, in the Library's segment vocabulary
(module `Classification.Segments`):

- a segment `Δ` of degree `n` (`Δ.degree = n`), of length `2t + 1`, so
  `t = (Δ.length − 1)/2`;
- a supercuspidal representation `ρ` of `GL_{Δ.rank}(F)` that represents the base of
  `Δ.twist t`, that is, the midpoint of `Δ`, and is unitarizable;
- `IsSegmentHead Δ δ`: `δ` is the irreducible head of `Δ`.

These are the fields of the Library's structure
`Classification.SquareIntegrableSegmentParameter` (module
`Classification.CenteredUnitarySegmentParametrization`). The statement quantifies over all
such data, so it does not depend on a choice of parameter.

## `DiscretePairPoleStatement`

Let `n, n' > 0` and let `π = (δ, δ')` be two blocks on the shape `Shahidi.twoBlocks n n'`.
Here `δ` and `δ'` are irreducible unitarizable square-integrable representations of
`GL_n(F)` and `GL_{n'}(F)`. They have parameters `(ρ, t)` and `(ρ', t')` as above. Let `σ`
be the transposition `Equiv.swap 0 1` of the two blocks, let `s ∈ ℂ²`, and put
`s₀ = s_0 − s_1`. Let `P(s)` be the conjunction of

- (a) `ρ ⊗ |det|^{i Im s₀} ≅ ρ'`. In Lean, the ranks of the two segments agree, and
  `SmoothRep.twist` of `ρ` by `determinantComplexPower (i Im s₀)` is isomorphic to `ρ'`.
- (b) `Re s₀ − (t + t') ∈ ℤ` and `−(1 + t + t') ≤ Re s₀ < −|t − t'|`.

Write `N(σ, π, ·)` for the normalized intertwining operator. Its presentations are the
rational families `P` with `IsNormalizedPresentation F ψ ν σ π P` (module `Normalized`).
The statement asserts:

1. If `P(s)` fails, `N(σ, π, ·)` is holomorphic at `s` (`IsNormalizedHolomorphicAt`).
2. If `P(s)` holds, `N(σ, π, ·)` is not holomorphic at `s`, and the pole is simple. There
   are a presentation `P₀` of `N(σ, π, ·)` and a rational family `Q` from `I(π, s')` to
   `I(σπ, σs')` (`RationalFamily`, module `Basic`), with `Q` regular at `s`
   (`IsRegularAt`), such that for all `s' ∈ ℂ²`
   `P₀.den(χ_{s'}) · Q.num(s') = Q.den(χ_{s'}) · (1 − q^{s₀ − s'₀}) · P₀.num(s')`,
   where `s'₀ = s'_0 − s'_1`. In Lean, `q^{−x}` is `RankinSelberg.spectralPoint q x`.

Wherever both denominators are nonzero, the equation in (2) says
`Q(s') = (1 − q^{s₀ − s'₀}) N(σ, π, s')`. So `Q` presents the family
`s' ↦ (1 − q^{s₀ − s'₀}) N(σ, π, s')`, and it is regular at `s`. The factor
`1 − q^{s₀ − s'₀}` vanishes to first order along `s'₀ ∈ s₀ + (2πi / log q) ℤ`. Hence the
pole of `N(σ, π, ·)` at `s` has order one, which is MW's "ces pôles sont simples". The
factor is a Laurent polynomial in the `q^{−s'_i}`. The statement multiplies by it through
cleared denominators, using only `RationalFamily`, `denAt` and `IsRegularAt`.

## Remark on condition (a)

MW print (a) as `ρ ≃ ρ'[Im(s₀)]`, which read literally twists by a real power of `|det|`.
The intended condition is that the cuspidal lines of `δ[s_0]` and `δ'[s_1]` meet, and the
twist there is by the unitary character `|det|^{i Im s₀}`. The cuspidal support of `δ[s_0]`
lies on `{ρ[s_0 + x] : x ∈ ℝ}`, and that of `δ'[s_1]` on `{ρ'[s_1 + x] : x ∈ ℝ}`. These
lines meet exactly when `ρ[i Im s₀] ≅ ρ'[x]` for some real `x`. Comparing the absolute
values of the central characters, both unitary, gives `x = 0`. This is the form stated in
Lean. The same condition governs MW's normalizing factor (1), printed p. 611:
`r(σ, π, s) = L(s₀ + |t − t'|, ρ × ρ̌') L(1 + s₀ + t + t', ρ × ρ̌')⁻¹ ε(s₀, δ × δ̌', ψ)⁻¹`.
For supercuspidal `ρ`, `ρ'`, the factor `L(z, ρ × ρ̌')` has a pole exactly where
`ρ[z] ≅ ρ'`. At `z = s₀ + |t − t'|` or `z = 1 + s₀ + t + t'`, which differ from `s₀` by
real numbers, this requires `ρ[i Im s₀] ≅ ρ'`.
