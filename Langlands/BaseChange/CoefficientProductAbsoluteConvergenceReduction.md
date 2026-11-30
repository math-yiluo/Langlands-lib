# Absolute convergence of the character–coefficient product from two estimates

`SquareIntegrableCoefficientProductAbsoluteConvergenceReductionStatement`
is the implication

`SquareIntegrableCharacterDiscriminantBoundStatement →
SquareIntegrableCoefficientDiscriminantIntegrabilityStatement →
SquareIntegrableCoefficientProductAbsoluteConvergenceStatement`

at universes `u` (field), `uV` (the character's representation) and `uW`
(the coefficient's representation).
`squareIntegrableCoefficientProductAbsoluteConvergenceReduction` proves it.

The two hypotheses are the estimates in Clozel, *Invariant harmonic
analysis on the Schwartz space of a reductive p-adic group* (1991): the
character bound `|D|^{1/2} |Θ_ρ| ≤ C` (§3, Proposition 4 with `r = 0`,
printed pp. 107–108, PDF pp. 118–119) and integrability of
`|D|^{-1/2}` against a square-integrable coefficient (Corollary 3 to
Theorem 2, printed p. 106, PDF p. 117). The conclusion is the absolute
convergence that Clozel's Corollary 4 derives from them, specialized to
the conjugate coefficient in formula (3.1), printed p. 110 (PDF p. 121).
The source has literature ID
`provided-698170812a35ff43dbc4156af9f67a8384f95d97d5836529575e646643af617b`
and SHA-256 `c5cb36139e9cf3ed29fe1338a45488236cc69abdc4806d5ba2180456faba08ba`.

## Proof

Fix the data of the absolute convergence statement: `F`, `n > 0`, a Haar
measure `μ` on the Borel central quotient, `ρ` and `π` with common unitary
central character, and a character density `Θ` of `ρ` with its values at
regular semisimple points.

1. Give `GL_n(F)` its Borel σ-algebra and take its Haar measure `μG`. The
   character bound gives `C` with `‖Θ(g)‖ |D(g)|^{1/2} ≤ C` at regular
   semisimple `g`, applied to the values `Θ(g)`. The integrability
   statement gives integrability of `|D|^{-1/2} ‖ℓ(π(g) v)‖` on the window
   `0 ≤ ord(det g) < n`.
2. `integrable_characterCoefficientProduct_iff_degreeWindow` reduces
   integrability of the descended product for `μ` to integrability of
   `g ↦ regularCharacterExtension Θ g · conj ℓ(π(g) v)` on the window for
   `μG`. The finite-integral part of integrability is the conclusion.
3. That function is the descended product composed with the quotient map
   (`characterCoefficientProduct_mk`). It is therefore measurable by
   `measurable_characterCoefficientProduct` and continuity of the quotient
   map.
4. It is dominated everywhere by `max C 0 · |D|^{-1/2} ‖ℓ(π(g) v)‖`. At a
   regular semisimple `g` the discriminant is nonzero. This follows from
   `det_ordinaryWeylDifferential`, which identifies `D(g)` with the
   determinant of an invertible endomorphism. Hence `|D(g)|^{1/2} > 0`, and
   `‖Θ(g)‖ ‖ℓ(π(g) v)‖` factors as
   `(‖Θ(g)‖ |D(g)|^{1/2}) · (|D(g)|^{-1/2} ‖ℓ(π(g) v)‖)`. Elsewhere the
   regular extension of `Θ` is zero.
5. Domination of a measurable function by an integrable one
   (`Integrable.mono'`) gives integrability on the window.

The proof uses neither the irreducibility of `π` nor the density property
of `Θ`.
