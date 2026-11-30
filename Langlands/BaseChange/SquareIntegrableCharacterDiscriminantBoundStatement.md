# Discriminant bound for the character of a square-integrable representation

`SquareIntegrableCharacterDiscriminantBoundStatement` states that the
character of a discrete-series representation of `GL_n(F)`, normalized by
the square root of the absolute Weyl discriminant, is bounded on the
regular semisimple set.

Here `F` is a nonarchimedean local field of characteristic zero and `n` is
any natural number. `ρ` is an irreducible representation of `GL_n(F)` that
is square-integrable modulo the center (`IsSquareIntegrable`, which
includes admissibility and a unitary central character). The statement
asserts a real constant `C` such that

`‖c‖ · |D(g)|^{1/2} ≤ C`

for every regular semisimple `g` and every complex number `c` with
`HasCharacterValue ρ hρ.isAdmissible g c`, that is, every local value
`c` of the distribution character of `ρ` at `g`. `D(g)` is
`weylDiscriminant g`, the coefficient of `X^n` in the characteristic
polynomial of `Ad(g) - 1` on the matrix algebra. `|·|` is
`LocalField.residueNormalizedAbsoluteValue F`, the absolute value
normalized by the residue field cardinality. The universes of the field
and of the representation carrier are independent.

The statement quantifies over every `n`. For `n = 0` the group has a
single element and a character value there is unique
(`HasCharacterValue.unique`), so a constant `C` exists trivially. The
derivation below concerns `n > 0`.

This file states the proposition and does not prove it.

## Source

Laurent Clozel, *Invariant harmonic analysis on the Schwartz space of a
reductive p-adic group*, in W. H. Barker and P. J. Sally (eds.),
*Harmonic Analysis on Reductive Groups*, Progr. Math. 101, Birkhäuser
(1991), §3, Proposition 4, printed p. 107 (PDF p. 118). For a tempered
irreducible admissible representation `π` and any Cartan subgroup
`T ⊂ G`, it gives constants `c = c(T)` and `r = r(T)` with

`|D_G(γ)|^{1/2} |Θ_π(γ)| ≤ c (1 + ‖γ‖)^r` for all `γ ∈ T_reg`.

The parenthetical remark at the end of the proof, printed p. 108
(PDF p. 119), states that one can take `r = 0`. Representations that are
square-integrable modulo the center with unitary central character are
tempered.

The proposition is the form of Proposition 4 with `r = 0` that is uniform
on the whole regular semisimple set. The character values and `|D|` are
invariant under conjugation. Every regular semisimple element is conjugate
into one of finitely many Cartan subgroups. This holds because, in
characteristic zero, `F` has only finitely many extensions of each degree.
The bound then follows with `C` the maximum of the constants `c(T)` over
these finitely many subgroups.

The source has literature ID
`provided-698170812a35ff43dbc4156af9f67a8384f95d97d5836529575e646643af617b`
and SHA-256 `c5cb36139e9cf3ed29fe1338a45488236cc69abdc4806d5ba2180456faba08ba`.

## Use

`CoefficientProductAbsoluteConvergenceReduction` combines this bound with
`SquareIntegrableCoefficientDiscriminantIntegrabilityStatement` to prove
`SquareIntegrableCoefficientProductAbsoluteConvergenceStatement`.
