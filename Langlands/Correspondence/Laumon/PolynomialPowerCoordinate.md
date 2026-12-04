# The local term of a power of an affine coordinate

Let \(\ell\) be prime and let \(k\) be a field of prime characteristic
different from \(\ell\). All schemes are objects over \(\operatorname{Spec} k\).
\(D(X)\) is the bounded constructible category of weil-conjectures with
\(\overline{\mathbf Q}_{\ell}\) coefficients, represented by
`Profinite.padicAlgClRingObj ℓ`. Write \(\mathbb{A}^1_k = \operatorname{Spec} k[X]\),
\(Z(f) = \operatorname{Spec} k[X]/(f)\), \(o\) for the origin `polynomialPoint 0`,
\(H = \overline{\mathbf Q}_{\ell}(1)[2]\) on the point, \(K_U\) for the dualizing
complex and \(\pi_U\) for the structure map. Let \(U\) be separated and of
finite type over \(k\), and let \(B\) be quasi-compact and proper over \(k\).

## The degree-one factor

Let \(t : U \to \mathbb{A}^1_k\), and let \(x\) be a rational point of \(U\) whose
square with \(o\) and \(t\) is cartesian, so that the zero fibre of \(t\) is the
point \(x\). Let \(\psi : \pi_U^* H \to K_U\).
`polynomialReducedPointFactor` is the integral of the Borel–Moore section of
`supportedClassPullback` of `polynomialOriginTransposedClass` (module
`PolynomialOriginSupport`) along this square, followed by
`dualizingPullbackComparison` (module `SupportedClassPullbackNormalization`)
for `dualizingCurveToConstant` and \(\psi\). It depends on \(t\), \(x\), the square
and \(\psi\).

## Powers of the coordinate

Let \(m > 0\). Let \(t : U \to \mathbb{A}^1_k\), \(i : B \to U\) and
\(v : B \to Z(X^m)\) form a cartesian square over the inclusion of \(Z(X^m)\).
Pasting it with the square of `isPullback_polynomialZeroInclusionOver` exhibits
\(B\) as the fibre of \(t^m\) over the origin. The section considered below is
`supportedBorelMooreSection` (module `RelativeSupportedSpecialization`) of
`polynomialOriginClass` for this pasted square. Its coefficients are compared
by `dualizingCurveToConstant` on \(\mathbb{A}^1_k\) and by \(\psi\) on \(U\).

- `integral_supportedPolynomialPower_eq_nsmul`: assume \(k\) is infinite. Let \(b\)
  be a rational point of \(B\) over the reduced origin in a cartesian square,
  and let \(x = i(b)\), with its cartesian square over \(o\). Then the integral of
  the section is \(m\) times `polynomialReducedPointFactor` for \(x\) and \(\psi\).
  The proof rewrites the section with `supportedBorelMooreSection_pullback`. It
  then applies `integral_polynomialPower_pullback_eq_nsmul` with the power
  identity `polynomialZeroIntegral_pow_eq_nsmul`.
- `integral_supportedPolynomialPower_eq_length`: assume \(k\) is algebraically
  closed, \(B\) has exactly one point \(b\), and the underlying morphism of \(v\)
  is étale. Then there are a rational point \(x\) of \(U\) and a cartesian square
  over \(o\) such that the integral of the section is
  \(\operatorname{length}_{\mathcal O_{B,b}} \mathcal O_{B,b}\) (read in
  \(\mathbb N\)) times `polynomialReducedPointFactor` for \(x\) and \(\psi\). The
  rational point comes from
  `exists_isPullback_polynomialOriginReduction_of_etale`, and the length is
  \(m\) by `length_etale_thickOrigin_stalk` (module `ThickOriginLength`).
