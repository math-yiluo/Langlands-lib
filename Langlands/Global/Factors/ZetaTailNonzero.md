# Large real parameters in a zeta integral with weight at most one

The Lemma of Deligne, Kazhdan and Vignéras, *Représentations des
algèbres centrales simples p-adiques* (1984), B.1.e, printed pp. 80–81,
divides two global functional equations written with partial
`L`-functions and `ε`-factors. Godement and Jacquet, *Zeta Functions of
Simple Algebras*, LNM 260 (1972), proof of Corollary 13.8, printed
pp. 180–181, build global zeta integrals from products of local tests and
sum them in (13.8.1). A comparison written with individual global zeta
integrals divides by the integral of one chosen test, which must then be
nonzero somewhere; the argument for this is derived and not taken from
either source. On the finite adeles the absolute value of the reduced
norm is at most one on the support of an integral test, with equality
exactly on a unit subgroup. This module isolates the measure-theoretic argument for
such integrals, on an arbitrary measure space `X` with measure `μ`.

## Results

Let `b : X → ℂ` be almost everywhere strongly measurable and let
`w : X → ℝ` be measurable and positive, with `w x ≤ 1` whenever
`b x ≠ 0`. Suppose `x ↦ b x · w(x)^{s₀}` is integrable for one real `s₀`.

- `tendsto_zetaWeight_integral`: as the real parameter `s` tends to
  `+∞`, `∫ b(x) w(x)^s dμ` tends to `∫_{w = 1} b dμ`.
- `eventually_zetaWeight_integral_ne_zero`: suppose in addition that
  `b` restricted to `{w = 1}` is the indicator of a measurable set `K`
  with `0 < μ K < ∞`, that is, `{w = 1}.indicator b = K.indicator 1`.
  Then `∫ b(x) w(x)^s dμ ≠ 0` for all sufficiently large real `s`.

## Proof

For `s ≥ s₀` the integrand is bounded by `|b(x)| w(x)^{s₀}`, since
`w ≤ 1` where `b ≠ 0`. Pointwise, `w(x)^s` tends to `1` where `w x = 1`
and to `0` where `w x < 1`. Dominated convergence gives the limit. Under
the hypothesis of the second result the limit is the real number
`μ(K) > 0`, so the integrals are eventually nonzero.
