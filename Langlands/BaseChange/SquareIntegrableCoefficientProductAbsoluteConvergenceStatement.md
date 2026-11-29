# Absolute convergence of a discrete-series character times a conjugate coefficient

`SquareIntegrableCoefficientProductAbsoluteConvergenceStatement` states the
finiteness of the norm integral in the character formula for a
square-integrable coefficient of `GL_n(F)`. Here `n > 0` and `F` is a
nonarchimedean local field of characteristic zero. The irreducible
representations `ρ` and `π` are square-integrable modulo the center and
have the same unitary central character.

The proposition is quantified over an ordinary character density `Θ`
of `ρ` with its local character values at regular semisimple points.
`characterCoefficientProduct` extends the regular part of `Θ` by zero
and descends its product with `conj ℓ(π(g)v)` to the Borel central
quotient. The assertion is that this function has finite norm integral for every
quotient Haar measure. The universes of the field and the two carriers
are independent.

`measurable_characterCoefficientProduct` proves Borel measurability for
any nonarchimedean local field and smooth coefficient representation with
the common unitary central character. The restriction of the quotient map
to the open regular semisimple set is continuous and open onto its image.
The character values and coefficient are locally constant on their
domains, so the product pulls back to a continuous function there.
Continuity descends to the open image by the quotient property. The product
is zero outside that image, which gives measurability of the zero extension.

`integrable_characterCoefficientProduct_iff_degreeWindow` allows the
absolute convergence estimate to be made on `GL_n(F)` over the window
`0 ≤ ord(det g) < n`. Restricted group Haar measure maps to a Haar
measure on the central quotient. Pullback along the quotient map
identifies integrability for this window measure with integrability of
the character times the conjugate coefficient on the window.
Haar uniqueness extends the equivalence to the supplied quotient
measure.

`locallyIntegrable_characterCoefficientProduct` proves local integrability
when `Θ` is a character density. The regular zero extension remains locally
integrable on the group. On every translate of a compact open subgroup, the
coefficient is bounded by continuity and compactness, so its product with the
extended character is integrable there. Restricted Haar measure on the
subgroup pushes forward to a positive finite multiple of the restricted
quotient Haar measure. The same holds on translates by left invariance.
The images of these translates are open neighborhoods covering the quotient,
which gives local integrability for the supplied quotient Haar measure.

The input comes from the absolute convergence of the integral in
Clozel, *Invariant harmonic analysis on the Schwartz space of a
reductive p-adic group* (1991), §3, formula (3.1) and its extension to
nontrivial central character, printed pp. 110–111 (PDF pp. 121–122).
Clozel's Corollary 4 uses the tempered character estimate in
Proposition 4 and the weighted integrability estimate in Corollary 3
to Theorem 2. The conjugate coefficient in formula (3.1) is
square-integrable and is a Schwartz function with the inverse central
character. The proposition retains the resulting integrability
requirement for that specific test function. With the measurability lemma,
it gives integrability of the descended product.

The source has literature ID
`provided-698170812a35ff43dbc4156af9f67a8384f95d97d5836529575e646643af617b`
and SHA-256 `c5cb36139e9cf3ed29fe1338a45488236cc69abdc4806d5ba2180456faba08ba`.
