# Transfer of the power calculation through the reduced origin

Let \(\ell\) be prime and let \(k\) be a field of prime characteristic
different from \(\ell\). All schemes are objects over \(\operatorname{Spec} k\).
\(D(X)\) is the bounded constructible category of weil-conjectures with
\(\overline{\mathbf Q}_{\ell}\) coefficients, represented by
`Profinite.padicAlgClRingObj ℓ`. Write \(\mathbb{A}^1_k = \operatorname{Spec} k[X]\),
\(Z(f) = \operatorname{Spec} k[X]/(f)\), \(o\) for the origin `polynomialPoint 0`,
and \(K\) for dualizing complexes. Throughout, \(m > 0\), and the hypothesis
"power identity" means
\[
  \texttt{polynomialZeroIntegral}(X^m) = m \cdot \texttt{polynomialZeroIntegral}(X)
\]
(module `PolynomialSupportSection`). This module assumes it as a hypothesis.
The module `PolynomialRootLocalTerm` proves it for infinite \(k\).

## Transposed classes on zero schemes

`polynomialZeroTransposedClass f` is the morphism
\(i_! \mathbf 1_{Z(f)} \to K_{\mathbb{A}^1_k}\), for the inclusion \(i\) of \(Z(f)\),
that corresponds to `polynomialZeroSection f` under the exceptional
adjunction. By `borelMooreOfSupportedTranspose_polynomialZero`, converting it
back gives `polynomialZeroSection f`. By `polynomialZeroTransposedClass_eq`,
it is the supported pullback `supportedClassPullbackFromPoint` of the
transposed origin class through the constant expression
`dualizingCurveToConstant` of \(K_{\mathbb{A}^1_k}\), followed by the inverse of
that expression.

## The class on the reduced origin

The rational point `polynomialOriginReduction` of \(Z(X^m)\) is a proper
universal homeomorphism onto \(Z(X^m)\). So `properSupportComparison`
(module `SupportedClassPullback`) for it is invertible
(`isIso_properSupportComparison`, module `SupportedClassProperPushforward`).

- `polynomialOriginTransposedClass` is the morphism
  \(o_! \mathbf 1 \to K_{\mathbb{A}^1_k}\) obtained from
  `polynomialZeroTransposedClass` of \(X^1\) through the inverse of this
  comparison for \(m = 1\).
- `integral_polynomialOriginTransposedClass`: the integral of its
  Borel–Moore section is `polynomialZeroIntegral X`. The proof uses
  `borelMooreOfSupportedTranspose_pushforward` and invariance of the integral
  under proper pushforward.
- `polynomialOriginClassOnReduction` is the same class, regarded on the
  composite of `polynomialOriginReduction` with the inclusion of \(Z(X^m)\).

## The multiple on the thick origin

- `polynomialZeroTransposedClass_pow_eq_nsmul`: assuming the power identity,
  `polynomialZeroTransposedClass` of \(X^m\) equals
  `properSupportComparison` for the reduced origin followed by \(m\) times
  `polynomialOriginClassOnReduction`. This is
  `supportedTranspose_eq_nsmul_pushforward` (module
  `SupportedClassProperPushforward`). Its integral hypothesis is the power
  identity together with `integral_polynomialOriginTransposedClass`.
- `polynomialZeroSupportedClass_pow_eq_nsmul` gives the same equality
  before composing with the inverse of `dualizingCurveToConstant`.
- `integral_polynomialPower_pullback_eq_nsmul`: let \(B\) be quasi-compact and
  proper over \(k\), and let \(U\) be separated and of finite type over \(k\).
  Let \(t : U \to \mathbb{A}^1_k\), \(i : B \to U\) and \(v : B \to Z(X^m)\) form a
  cartesian square over the inclusion of \(Z(X^m)\). Let \(b\) be a rational point
  of \(B\) over the reduced origin in a cartesian square, and let \(x = i(b)\) be
  the rational point of \(U\) over \(o\) in a cartesian square. Then, for any
  coefficient map \(\nu : t^* K_{\mathbb{A}^1_k} \to K_U\), assuming the power
  identity, the following holds. The integral of the section of
  `supportedClassPullback` of `polynomialZeroTransposedClass` of \(X^m\),
  followed by \(\nu\), is \(m\) times the integral of the section of
  `supportedClassPullback` of `polynomialOriginTransposedClass` along the
  square for \(x\), followed by \(\nu\). This is
  `integral_supportedPullback_eq_nsmul_of_reduction`.
