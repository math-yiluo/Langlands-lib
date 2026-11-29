# From the character density and absolute convergence to the coefficient trace

`integral_characterCoefficientProduct_eq_formalDegree` computes the
integral of the regular character of `ρ` times a conjugate coefficient
of `π` on the Borel central quotient of `GL_n(F)`. It assumes an ordinary
character density with its regular values and integrability of the
product for the given Haar measure `μ`. The value is
`d⁻¹ conj ℓ(v)` when `ρ` and `π` are equivalent, and zero otherwise.
Here `d` is the formal degree of `π` for `μ`. The representations have
a common unitary central character and independent carrier universes.

The proof uses `characterCoefficientProduct` for the central descent.
`IsCharacterFunction.regularCharacterExtension` preserves the character
distribution identity for the zero extension. For any compact open
subgroup fixing `v`, `exists_integral_traceCoefficient_mul_star_coefficient`
supplies the compressed trace pairing and evaluates it by Schur
orthogonality. Compact-open averaging identifies that integral with
the character integral, both for the original quotient measure `μ`.

`squareIntegrableCoefficientCharacterFormulaReduction` proves
`SquareIntegrableCoefficientCharacterFormulaReductionStatement`. Given
`CharacterLocalIntegrabilityStatement` and
`SquareIntegrableCoefficientProductAbsoluteConvergenceStatement`, it obtains
`SquareIntegrableCoefficientCharacterFormulaStatement` at its exact
universes. The character supplied by local integrability has local
values by `IsCharacterFunction.hasCharacterValue`. The proof chooses
its regular zero extension as the witness before introducing the
remaining representation, measure, vector and functional. It takes
the descended product as the quotient witness, combines its Borel
measurability with the finite norm integral, and uses compact-open
averaging to establish the equality
for every trace pairing with the specified pullback.

The character formula and Schur evaluation correspond to Clozel,
*Invariant harmonic analysis on the Schwartz space of a reductive
p-adic group* (1991), §3, Corollary 4 and the proof of Theorem 3,
formula (3.1) on printed pp. 110–111 (PDF pp. 121–122). The implemented
comparison uses the ordinary character identity on compactly supported
tests and the separate quotient integrability hypothesis.

The source has literature ID
`provided-698170812a35ff43dbc4156af9f67a8384f95d97d5836529575e646643af617b`
and SHA-256 `c5cb36139e9cf3ed29fe1338a45488236cc69abdc4806d5ba2180456faba08ba`.
