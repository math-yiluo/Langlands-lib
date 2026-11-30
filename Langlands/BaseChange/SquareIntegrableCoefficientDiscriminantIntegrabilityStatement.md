# Discriminant-weighted integrability of a square-integrable coefficient

`SquareIntegrableCoefficientDiscriminantIntegrabilityStatement` states that
a matrix coefficient of a representation of `GL_n(F)` that is
square-integrable modulo the center remains integrable after it is
multiplied by the inverse square root of the absolute Weyl discriminant.

Here `F` is a nonarchimedean local field of characteristic zero and `n` is
any natural number. `π` is a representation of `GL_n(F)` that is
square-integrable modulo the center (`IsSquareIntegrable`, which includes
admissibility and a unitary central character), `v` is a vector and `ℓ`
is a smooth linear functional of `π`. For every Borel Haar measure `μG` on
`GL_n(F)` the statement asserts that

`g ↦ |D(g)|^{-1/2} ‖ℓ(π(g) v)‖`

is `μG`-integrable on the window `0 ≤ ord_F(det g) < n`
(`degreeWindow (determinantOrder F n) n 0`). `D(g)` is
`weylDiscriminant g` and `|·|` is
`LocalField.residueNormalizedAbsoluteValue F`. The weight is written
`(Real.sqrt |D(g)|)⁻¹`. Where `D(g) = 0` it takes the value `0` of the
real inverse at zero. Those `g` are not regular semisimple, so they form
a Haar null set and do not affect integrability. The universes of the
field and of the representation carrier are independent.

The statement quantifies over every `n`, including `n = 0`. For `n = 0`
the window is defined by `0 ≤ ord_F(det g) < 0`, so it is empty, and the
assertion is integrability for the zero measure, which holds for every
function. The content of the statement is the case `n > 0`, to which the
derivation below applies.

This file states the proposition and does not prove it.

## Source and derivation

Laurent Clozel, *Invariant harmonic analysis on the Schwartz space of a
reductive p-adic group*, in W. H. Barker and P. J. Sally (eds.),
*Harmonic Analysis on Reductive Groups*, Progr. Math. 101, Birkhäuser
(1991), Corollary 3 to Theorem 2, printed p. 106 (PDF p. 117). It states
that there is `N ≥ 0` with

`∫_G |D(g)|^{-1/2} Ξ(g) (1 + ‖g‖)^{-N} dg < ∞`.

Clozel deduces it from Corollary 2 by the Weyl integration formula.

For `n > 0` the proposition is a derived form for coefficients. By Harish-Chandra's
theory, the coefficients of a representation that is square-integrable
modulo the center belong to the Schwartz space of `G` modulo `Z`.
Thus `|ℓ(π(g) v)|` is bounded by a multiple of `Ξ(g) (1 + σ(g))^{-M}` for
every `M`, with `σ` the norm modulo the center. In the Library the
rational form of this decay is `hasRapidlyDecreasingCoefficientsOn_of_squareIntegrable`
in `Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSquareIntegrableDecayProof`.
For `n > 0`, on the window the norm on `GL_n(F)` and the norm modulo the
center are comparable, since a central element that moves `g` into the
window has its order bounded by the norm of `g`. Clozel's integral
therefore dominates the window integral.

Equivalently, for `n > 0`, both `|D|` and `|ℓ(π(g) v)|` are invariant
under the center. Multiplying `g` by a scalar of order `k` changes
`ord_F(det g)` by `n k`, so every coset of the center meets the window,
and the window maps onto `G / Z` with fibres the compact group of unit
scalars. The statement then expresses the finiteness of
`∫_{G/Z} |D|^{-1/2} |ℓ(π(g) v)|`. This comparison fails for `n = 0`,
where the window is empty and the quotient is a point.

The source has literature ID
`provided-698170812a35ff43dbc4156af9f67a8384f95d97d5836529575e646643af617b`
and SHA-256 `c5cb36139e9cf3ed29fe1338a45488236cc69abdc4806d5ba2180456faba08ba`.

## Use

`CoefficientProductAbsoluteConvergenceReduction` combines this
integrability with `SquareIntegrableCharacterDiscriminantBoundStatement`
to prove `SquareIntegrableCoefficientProductAbsoluteConvergenceStatement`.
