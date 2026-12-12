# The `K`-conjugation average on the Schwartz space

Module `Langlands.Representation.RealReductive.ConjugationAverageSchwartzStatement`, namespace
`Langlands.RealReductive`. The module states one proposition,
`ConjugationAverageSchwartzStatement`, and proves nothing.

## Setting

`R : RealReductiveGroup 𝔸 G` is any linear real reductive group of the Library (module
`Langlands.Representation.RealReductive.Basic`), with maximal compact subgroup `K`, zero group
`⁰G` and Lie algebra `Lie(⁰G) = R.zeroGroupLieAlgebra`, with no further hypothesis. For Iwasawa
coordinates `d` of `R` (module `Langlands.Representation.RealReductive.Schwartz`):

- `R.schwartzSpace d` is the Harish-Chandra Schwartz space `𝒞(⁰G)`;
- `schwartzDerivativeSeminorm d left right r f` is the seminorm
  `sup_x Ξ(x)⁻¹ (1 + σ(x))^r |(left · right · f)(x)|` in `[0, ∞]`, for words `left`, `right` of
  invariant derivatives along `Lie(⁰G)` acting from the left and from the right;
- `R.conjugationAverage f` is the function `f̄(x) = ∫_K f(k x k⁻¹) dk` on `⁰G`, for the
  normalized Haar measure of `K` (module `Langlands.Representation.RealReductive.ConstantTerm`).

## Statement

`ConjugationAverageSchwartzStatement` says: for all `𝔸, G, R, d`,

- **(a)** if `f ∈ 𝒞(⁰G)` then `f̄ ∈ 𝒞(⁰G)`;
- **(b)** for all words `left`, `right` in `Lie(⁰G)` and every `r ≥ 0` there are `C ≥ 0`, a
  number `n` and words `left' i`, `right' i` and weights `s i` (`i < n`) such that for every
  `f ∈ 𝒞(⁰G)`

  `ν_{left, right, r}(f̄) ≤ C · Σ_i ν_{left' i, right' i, s i}(f)`,

  where `ν = schwartzDerivativeSeminorm d`.

Together, (a) and (b) say that `f ↦ f̄` is a continuous linear map of `𝒞(⁰G)` into itself.

## Relation to the source

Wallach 1988, 7.4.4 (1) (printed p. 245) defines the average `f̄` and uses it as an element of
`𝒞(G)` in 7.4.4–7.4.10 without separate proof. The statement here records that property for the
Library's Schwartz space `𝒞(⁰G)` (Knapp 1986, §XII.4, printed p. 450). It follows from three
facts: `Ξ(k x k⁻¹) = Ξ(x)` and `σ(k x k⁻¹) = σ(x)` for `k ∈ K`; an invariant derivative of
`x ↦ f(k x k⁻¹)` along `X` is the derivative of `f` along `Ad(k) X` at `k x k⁻¹`; and `Ad(K)` is
a bounded set of operators on `Lie(⁰G)`, `K` being compact. Expanding `Ad(k) X` in a basis
expresses each derivative of `f̄` through finitely many derivatives of `f` of the same orders with
coefficients bounded on `K`, which gives (b) with `s i = r`, and the smoothness of `f̄` follows by
differentiating under the integral over the compact group `K`.

The module states the proposition and does not prove it.

## Sources

- N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988: 7.4.4 (1), printed p. 245.
- A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
  Princeton University Press, 1986: §XII.4, printed p. 450 (the Schwartz space).
