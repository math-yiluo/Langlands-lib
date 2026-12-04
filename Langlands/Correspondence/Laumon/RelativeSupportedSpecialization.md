# Specialization of a supported class in a product family

Let \(\ell\) be prime and let \(k\) be a field of prime characteristic
different from \(\ell\). All schemes are objects over \(\operatorname{Spec} k\)
that are separated and of finite type over \(k\) (locally of finite type and
quasi-compact). \(D(X)\) is the bounded constructible category of
weil-conjectures with \(\overline{\mathbf Q}_{\ell}\) coefficients, represented
by `Profinite.padicAlgClRingObj ℓ`. Write \(f^*\), \(f^!\), \(\mathbf 1_X\) and
\(K_X\) (`dualizingComplex' ℓ X`) for ordinary pullback, exceptional inverse
image, the unit and the dualizing complex. Let \(\pi_X : X \to \operatorname{Spec} k\)
be the structure map.

## Supported Borel–Moore sections

Let \(z : W \to A\) be the support map of a supported class
\(\gamma : \mathbf 1_W \to z^! C\), and let a cartesian square
\(d : Z' \to W\), \(i : Z' \to V\) over \(z\) and \(F : V \to A\) be given.
Let \(H\) be a complex on the point, with \(\rho : C \to \pi_A^* H\) and
\(\nu : \pi_V^* H \to K_V\). The Borel–Moore section
`supportedBorelMooreSection` of \(Z'\) pulls back the transposed class of
\(\gamma\) followed by \(\rho\) along the square with
`supportedClassPullbackFromPoint`. It then composes with \(\nu\) and converts
the result with `borelMooreOfSupportedTranspose` (module
`SupportedClassBorelMoore`).

`supportedBorelMooreSection_eq_adjunction` expresses this section through the
exceptional adjunction. It is the base change `pullbackRelativeClass` of
\(\gamma\) along the square, followed by \(i^!\) of the comparison
\(F^* C \to F^* \pi_A^* H \cong \pi_V^* H \to K_V\), and then by the composition
isomorphism \(i^! K_V \cong K_{Z'}\).

## Fibres of a product family

Let \(X\) be the product of \(V\) and a parameter scheme \(T\) over \(k\), with
projections \(q : X \to V\) and \(p : X \to T\), and let \(F : X \to A\). The
coefficient comparison `supportedFamilyComparison`
\[
  F^* C \xrightarrow{F^* \rho} F^* \pi_A^* H \cong \pi_X^* H \to p^! \mathbf 1_T
\]
uses `relativeDualizingFromConstant` (module `RelativeDualizingCoherence`) in
its last step.

Let \(t\) be a rational point of \(T\), and let \(j : V \to X\) be the inclusion
of its fibre, a cartesian square over \(t\) with \(q \circ j\) the identity.
Let \(i : Z \to X\) be the pullback of the support \(z\) along \(F\), and let
\(Z'\) be the fibre of \(Z\) over \(t\), with \(i' : Z' \to V\).

- `dualizingComplexComp_hom_eq` writes the comparison of dualizing
  complexes along a map through the composition isomorphism of exceptional
  inverse images. It holds by definition.
- `relativeFibreSection_paste_vert` computes the fibre section
  `relativeFibreSection` of a class relative to \(p \circ i\) through the
  pasted cartesian square, the composition isomorphism for
  \(i'^! (\pi_V)^!\), and the identification \(t^* \mathbf 1_T \cong \mathbf 1\).
- `relativeFibreSection_relativeSupportedClass`: let a comparison
  \(\theta : F^* C \to p^! \mathbf 1_T\) be given. Suppose its pullback along
  \(j\), followed by `relativeDualizingBaseChange`, is the comparison
  \((F \circ j)^* C \to K_V\) built from \(\rho\) and \(\nu\). Then the
  fibre over \(t\) of the relative class `relativeSupportedClass` built from
  \(\gamma\) and \(\theta\) is `supportedBorelMooreSection` for the restricted
  map \(F \circ j\). The proof uses the base-change law of
  `relativeSupportedClass` and `supportedBorelMooreSection_eq_adjunction`.
- `relativeFibreSection_supportedFamily` gives the case
  \(\theta = \) `supportedFamilyComparison`. The required compatibility
  follows from `relativeDualizingFromConstant_rationalFibre` and the pasting
  law of `upperStarFromPointIso`.
