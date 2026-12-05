# Weighted orbital integrals of windowed conjugate coefficients

The determinant-weighted version of the coefficient formula of
Deligne–Kazhdan–Vignéras, Introduction §g, printed pp. 36–37, supplies a
character value and evaluates the inverse-weighted integral on the full
central quotient. The proof uses the Haar measure obtained by pushing forward
the restriction of the group measure to the norm determinant window of
`normDeterminantWindowMeasure`. Its width is the norm determinant order
of a supplied scalar. A compact support on the central quotient lifts to
a compact support after inserting the window, since the norm window bounds
the ordinary determinant order. With the trivial character and the identity
intertwiner the same formula computes the ordinary orbital integral over
the extension field, with the same norm determinant window.

Complex conjugation changes the inverse weight to the positive weight of
Henniart–Herb, §3.4, printed p. 140. The Weil formula for the determinant
window then replaces the group integral with the weighted orbital integral
times the volume of the centralizer window. The determinant window in the
test function is constant on the conjugacy class and contributes its value
`w_k(γ)` at the elliptic element `γ`, which is `0` when `γ` lies outside the
window. The test function `f(g) = w_k(g) · conj ℓ(π(g)(Av))` has the value
`f(1) = conj(ℓ(Av))` at the identity, because the window has positive width
`k` and contains the identity. Separately, the factor inside the conjugation on
the right side of the identity is `d⁻¹ ℓ(v) Θ`: it contains `ℓ(v)`, and the
intertwiner `A` enters it only through the twisted character value `Θ`. The
resulting identity is stated in full under
`kappaWindowedCoefficientOrbital` below.

## Declarations

- `hasCompactSupport_determinantWindow_conjCoefficient_orbit`: for an irreducible
  supercuspidal `π` of `GL_n(F)`, `0 < n`, a vector `x`, a smooth functional `ℓ` and a regular
  elliptic `γ`, the windowed orbit `g ↦ w_k(g) · conj ℓ(π(g⁻¹ γ g) x)` has compact support on
  `GL_n(F)`, where `w_k` is the norm determinant window of length `k`.
- `kappaWindowedCoefficientOrbital`: the orbital identity described above, for a
  `κ`-intertwiner `A` of `π` and a `κ` trivial on the determinants of the centralizer of `γ`:
  the volume of the window on the centralizer times the `κ`-orbital integral of
  `g ↦ w_k(g) · conj ℓ(π(g)(A v))` equals `w_k(γ) · conj(d⁻¹ ℓ(v) Θ)`, where `Θ` is the
  twisted character value of `(π, A)` at `γ` and `d` is the formal degree for the window
  measure on the central quotient.
