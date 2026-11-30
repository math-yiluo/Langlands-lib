# Cone shift equations from affine exponent labels

## Statement

`StandardParabolicFamily.SiegelConeAffineShiftStatement` concerns a standard
parabolic family, a target index `J` with parabolic `Q`, a parabolic `P` with a
root presentation `r`, and a homomorphism `j : T₀ ⟶ T` to the maximal split torus.
Its hypotheses are the following.

- `j` is part of a Siegel algebraic setup (`IsSiegelAlgebraicSetup`), and the
  aperture `δ` is positive.
- `rem` is a family of functions on the adelic points indexed by the complex
  parameters of `P`, and `D` is a set of such parameters containing every
  imaginary parameter. For each point `g` the scalar function `λ ↦ rem λ g` is
  meromorphic in linear coordinates with domain of holomorphy `D`
  (`IsMeromorphicInCoordinatesOn`); `D` is the same for all `g`.
- There are `k` normalized affine labels \(L_i\lambda + c_i\), with \(L_i\) complex
  linear from the parameters of `P` to those of `Q` and \(c_i\) a parameter of `Q`,
  and a degree `d`.
- Each label has a real coefficient vector `coeff i` indexed by the complementary
  simple roots (the simple roots not in `J`). **Every coefficient is nonpositive
  and each label has at least one strictly negative coefficient.**
- For every real parameter `x`, every positive split point `b` of `Q` and every
  point `s` of the positive torus `T₀` with the same image in the adelic points,
  the real part of the label at the imaginary parameter `i x`, paired with the
  logarithm of `b`, equals \(\sum_\alpha \mathrm{coeff}_i(\alpha)\,\log|\alpha(s)|\),
  the sum over the complementary simple roots. The coefficient vector does not
  depend on `x`, `b` or `s`.
- There is `R` such that for every parameter `λ` regular with constant `R` and
  every positive split point `b` of `Q`, the function `rem λ` is annihilated by
  the translation polynomial
  \(\prod_i (X - b^{L_i\lambda + c_i + \rho_Q})^{d+1}\) at `b`
  (`IsTranslationPolynomialSolution`), where \(\rho_Q\) is the half-modulus
  parameter of `Q`.

The conclusion: there is a rate `ε > 0` such that for every real parameter `x` the
function `rem (i x)` satisfies `HasConeShiftEquations` for `J` with aperture `δ`,
rate `ε` and order \(k(d+1)\). The rate does not depend on `x`.

Without the sign condition the conclusion fails: a label with zero coefficient
vector gives roots of norm equal to the square root of the Siegel modulus, with no
decay.

## Proof

At a positive split-component point, a function with a polynomial orbit of degree
at most `d` and exponent \(\mu\) is killed by the translation polynomial with the
single root \(b^{\mu}\) of multiplicity \(d+1\), and the product of these
polynomials kills a finite sum; this is how the regular equation arises in the
application to polynomial orbit expansions.
`isTranslationPolynomialSolution_of_regularAffineShifts` uses the equivalence
between \(\mathrm{Fin}(k)\times\mathrm{Fin}(d+1)\) and \(\mathrm{Fin}(k(d+1))\) to
list the roots with multiplicity. They are entire in the parameter. The identity
theorem for the resulting translation equation carries it from the regular chamber
to every parameter of the domain of holomorphy `D`, in particular to the imaginary
parameters. The product formula applies at parameters where labels coincide.

The images of the `k` labels under `coeff` form a finite set of coefficient
vectors, each nonpositive with a strictly negative entry. `siegelConeAffineShift`
applies `siegelConeExponentBound` to this set: it lifts each admissible cone point
of `T₀` to a positive split point of `Q` and bounds every root by the square root
of the Siegel modulus times one decaying exponential
\(e^{-\varepsilon \log|\alpha|}\) for each complementary simple root \(\alpha\).
The strictly negative entries and the comparability of the complementary root
logarithms on the cone of aperture `δ` give the single positive rate. This yields
`HasConeShiftEquations` at every imaginary parameter, with order \(k(d+1)\).

## Relation to the sources

The argument is the shift-equation form of the exponent and
multiplicity bounds used in Delorme's Lemma 5.1 and its application to
Eisenstein series in Lemma 5.3. With the actual complementary Bruhat
sum as the family, the affine orbit expansion is the one from Delorme
(4.4) and Lapid (13).

## Sources

- P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023)
  109107, (4.4), p. 17, and the proofs of Lemmas 5.1 and 5.3, pp. 18–20.
- E. Lapid, *On Arthur's asymptotic inner product formula of truncated
  Eisenstein series*, Clay Math. Proc. 13 (2011), (13), Lemma 6 and
  Corollary 2, pp. 322–323.
