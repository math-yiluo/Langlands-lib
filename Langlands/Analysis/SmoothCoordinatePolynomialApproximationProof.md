# Proof of rapid coordinate polynomial approximation

Lean module: `Langlands.Analysis.SmoothCoordinatePolynomialApproximationProof`.
The theorem `smoothCoordinatePolynomialApproximation` proves
`SmoothCoordinatePolynomialApproximationStatement.{u, v}`, with both universe
parameters free. It uses `exists_uniformFourierBoxApproximation` from
`Langlands.Analysis.SmoothCoordinateFourier` and Mathlib's Chebyshev polynomials
`Polynomial.Chebyshev.T`.

## Construction of the polynomials

Fix `J`, the compact set `S`, the radius `r > 0`, the smooth function `F` and the
exponent `q`. `exists_uniformFourierBoxApproximation` gives a constant `C ≥ 0` and
coefficients `c y a`. For `z : J → Circle`, the box partial sum of order `m`
approximates `F (cosineCoordinates r z, y)` within `C / (m + 1)^q`. The proof uses
the same constant `C`.

For a coordinate `j` and an integer `k`, the private polynomial
`coordinateChebyshev r j k` is the Chebyshev polynomial `T_k` evaluated at
`X j / r`. Its total degree is at most `|k|`. The approximating polynomial is
`P m y = ∑ a ∈ coordinateFrequencyBox m, c y a * ∏ⱼ coordinateChebyshev r j (a j)`.
Every frequency in the box has `|a j| ≤ m`. So each product has total degree at
most `card J * m`, and so does the sum.

## The error bound

Let `x` lie in the box `|x j| ≤ r`. Lift it to the circle point `z` with
coordinates `Circle.exp (arccos (x j / r))`. Then `cosineCoordinates r z = x`.
Mathlib's identity `T_k (cos θ) = cos (k θ)` evaluates each Chebyshev factor at
`x` as `Re (z j ^ k)`.

For each choice `s : J → Bool`, invert the coordinates `z j` with `s j = false`.
This does not change `cosineCoordinates r z`. So each reflected point satisfies
the Fourier-box error bound at the same point `x`. Fix a frequency `a`. Average the
conjugated characters `conj (torusCharacter a ·)` over the `2^(card J)` reflected
points. The finite product-of-sums identity `Fintype.prod_sum` computes this
average as `∏ⱼ Re (z j ^ a j)`. Hence `P m y` evaluated at `x` is the average,
over all reflections, of the Fourier box partial sums at the reflected points.

Finally, if a value lies within `δ` of every term of a finite family, the triangle
inequality puts it within `δ` of the family's mean. This is the private lemma
`norm_sub_mean_le`. Applied with `δ = C / (m + 1)^q`, it gives the required bound
`‖F (x, y) - (P m y)(x)‖ ≤ C / (m + 1)^q`, uniformly for `y ∈ S` and `x` in the
box.

## Provenance

The route is the one described in the target Markdown. Pull the box back through
`x j = r cos θⱼ` and truncate the Fourier series on the product of circles.
Symmetrize the truncation into products of cosines and identify `cos (k θ)` with
the Chebyshev polynomial `T_k (cos θ)`. This is the classical Chebyshev–Fourier
argument for Jackson-type polynomial approximation of smooth functions. Here the
argument is carried out with the decay and inversion estimates for torus Fourier
coefficients that the Library proves.
