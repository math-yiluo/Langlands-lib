# Integration of a monic polynomial family

Let \(\ell\) be prime and let \(k\) be a field of prime characteristic
different from \(\ell\). All schemes are objects over \(\operatorname{Spec} k\)
that are separated and of finite type over \(k\). \(D(X)\) is the bounded
constructible category of weil-conjectures with \(\overline{\mathbf Q}_{\ell}\)
coefficients, represented by `Profinite.padicAlgClRingObj ℓ`. Write
\(\mathbb{A}^1_k = \operatorname{Spec} k[X]\) and \(Z(f) = \operatorname{Spec} k[X]/(f)\).

## The class of the origin and its pullbacks

`polynomialOriginClass` is the class `sectionClass` (module
`SectionCoincidenceClass`) of the origin `polynomialPoint 0`, viewed as a
section of the structure morphism of \(\mathbb{A}^1_k\). It is a morphism from
the unit of the point to the exceptional inverse image of the dualizing
complex of \(\mathbb{A}^1_k\) along the origin.

For \(f \in k[X]\), `polynomialZeroSection f` is the Borel–Moore section of
\(Z(f)\) given by `supportedBorelMooreSection` (module
`RelativeSupportedSpecialization`). It pulls the origin class back along the
coordinate map \(f : \mathbb{A}^1_k \to \mathbb{A}^1_k\), whose fibre over the
origin is \(Z(f)\). Coefficients are compared through `dualizingCurveToConstant`
(module `RelativeDualizingCoherence`), which expresses the dualizing complex of
\(\mathbb{A}^1_k\) as the pullback of \(\overline{\mathbf Q}_{\ell}(1)[2]\) from the
point. When \(f\) is monic, \(Z(f)\) is proper over \(k\), and
`polynomialZeroIntegral f` is the integral of this section, an endomorphism of
the unit of the point.

## Families over an affine parameter scheme

Let \(R\) be a finitely generated \(k\)-algebra and \(F \in R[X]\).
`polynomialFamilyRelativeClass F` is the class of the zero scheme of \(F\)
relative to \(\operatorname{Spec} R\). It is the class `relativeSupportedClass`
for the origin class and the coordinate map of \(F\). Its coefficient
comparison is `supportedFamilyComparison` for the product
\(\operatorname{Spec} R[X] = \mathbb{A}^1_k \times_k \operatorname{Spec} R\).

`polynomialFamilyRelativeClass_specialize`: at a \(k\)-algebra map
\(a : R \to k\), the fibre section `relativeFibreSection` of this class is
`polynomialZeroSection` of the polynomial \(a(F)\) obtained by applying \(a\) to
the coefficients. The proof applies `relativeFibreSection_supportedFamily` to
the fibre squares of the module `PolynomialZeroFamilyOver`.

`polynomialZeroIntegral_specialize_eq`: let \(F\) be a monic polynomial over
\(k[\lambda]\). The integrals of `polynomialZeroSection` at the specializations
\(\lambda = a\) and \(\lambda = b\), for \(a, b \in k\), are equal. The zero
scheme of \(F\) is finite over the parameter line \(\operatorname{Spec} k[\lambda]\),
which is preconnected. The equality is then
`relativeFibreSection_integral_eq` (module `RelativeFibreIntegralConstancy`).

## Moving roots

`movingRootPolynomial` (module `PolynomialZeroFamily`) for roots
\(a_1, \dots, a_m\) is the monic polynomial \(\prod_i (X - \lambda a_i)\) over
\(k[\lambda]\). Its fibre at \(\lambda = 0\) is \(X^m\), and its fibre at
\(\lambda = 1\) is \(\prod_i (X - a_i)\).

- `polynomialZeroIntegral_X_sub_C`: for \(a \in k\), the integral for \(X - a\)
  equals the integral for \(X\). This is the case \(m = 1\) of the previous item.
- `polynomialZeroIntegral_pow_eq_sum`: for pairwise distinct
  \(a_1, \dots, a_m \in k\), the integral for \(X^m\) is the sum over \(i\) of
  the local terms `BorelMooreSection.localTerm` of `polynomialZeroSection` for
  \(\prod_i (X - a_i)\) at the root points `splitRootComponentOver`. The proof
  combines specialization at \(0\) and \(1\) with the decomposition of the
  integral over disjoint open and closed components that cover the scheme
  (`BorelMooreSection.integral_eq_sum_localTerm` of weil-conjectures).
