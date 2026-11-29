# Reduction of the nonelliptic quotient integral to orbital vanishing

`SquareIntegrableCoefficientNonellipticOrbitalVanishingStatement` states the Selberg
principle for conjugate coefficients of irreducible representations of `GL_n(F)`
that are square-integrable modulo the center. The orbital integral is over the
left quotient by a maximal torus with a measure compatible with Haar measure on
the group and on the torus. It vanishes at every nonelliptic regular point of
the torus. This assertion uses the total Bochner integral. The field and
representation carrier have independent universes.

`squareIntegrableCoefficientNonellipticWeylReduction` derives
`SquareIntegrableCoefficientNonellipticVanishingStatement` from that orbital
vanishing statement. It takes the indicator of the complement of the open image
of the regular elliptic set in `GL_n(F) / Z`. The pullback of this image is the
regular elliptic set, so the indicator gives the required formula on
representatives and preserves the integrability of the original quotient product.

The image of group Haar measure restricted to the determinant window
`0 ≤ ord(det g) < n` is Haar measure on the central quotient.
Haar uniqueness allows the proof to compute the given integral using this
normalization. The quotient integral becomes the integral of the pullback
on the window. The nonregular set has measure zero, so the ordinary Weyl
decomposition applies to the resulting integrable function on the group.
For a regular torus point `t`, membership in the determinant window and
regular ellipticity are both invariant under conjugation. The class function
also has constant value along the orbit. Each inner integral thus vanishes.
For elliptic `t` the indicator is zero. For nonelliptic `t` the orbital
vanishing hypothesis gives zero after the class function and the window
indicator are factored out.

Clozel's *Invariant harmonic analysis on the Schwartz space of a reductive
p-adic group* (1991), §3, Proposition 5 (i), printed pp. 108–109 (PDF
pp. 119–120), gives the Selberg principle. Its use in the proof of
Theorem 3, printed p. 110 (PDF p. 121), gives the Weyl integration step.
The determinant window implements the Haar comparison for `GL_n(F)` using
`windowMeasure_isHaarMeasure`.

The source has literature ID
`provided-698170812a35ff43dbc4156af9f67a8384f95d97d5836529575e646643af617b`
and SHA-256 `c5cb36139e9cf3ed29fe1338a45488236cc69abdc4806d5ba2180456faba08ba`.
