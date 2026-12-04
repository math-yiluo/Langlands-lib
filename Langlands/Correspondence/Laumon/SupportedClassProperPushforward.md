# Proper pushforward and pullback of a supported class

Let \(\ell\) be prime and let \(k\) be a field of prime characteristic
different from \(\ell\). The schemes are objects over \(\operatorname{Spec} k\).
In the first part they are separated and of finite type over \(k\). In the
second part the supports are quasi-compact and proper over \(k\). \(D(X)\) is
the bounded constructible category of weil-conjectures with
\(\overline{\mathbf Q}_{\ell}\) coefficients, represented by
`Profinite.padicAlgClRingObj ℓ`. Write \(f_!\) and \(f^!\) for the lower and
upper shriek functors, \(\mathbf 1_X\) for the unit and \(K_Y\)
(`dualizingComplex' ℓ Y`) for the dualizing complex.

A transposed supported class along \(f : X \to Y\) is a morphism
\(f_! \mathbf 1_X \to K_Y\). `borelMooreOfSupportedTranspose` (module
`SupportedClassBorelMoore`) converts it into a Borel–Moore section of \(X\)
through the exceptional adjunction.

## Pushforward along a proper support map

For a proper map \(r : W \to X\), `properSupportComparison r f` (module
`SupportedClassPullback`) is a morphism
\(f_! \mathbf 1_X \to (f \circ r)_! \mathbf 1_W\). It is built from
`properUnitClass` \(\mathbf 1_X \to r_! \mathbf 1_W\) of weil-conjectures and the
composition isomorphism of lower shriek functors.

- `isIso_properUnitClass_of_universalHomeomorphism` and
  `isIso_properSupportComparison`: if \(r\) is moreover a universal
  homeomorphism, both maps are isomorphisms. The ordinary adjunction unit
  is then invertible by topological invariance.
- `borelMooreOfSupportedTranspose_pushforward`: for
  \(\xi : (f \circ r)_! \mathbf 1_W \to K_Y\), the section of
  `properSupportComparison r f` followed by \(\xi\) is the proper pushforward
  `BorelMooreSection.pushforward r` of the section of \(\xi\). The proof
  transposes through the exceptional adjunction on \(Y\). It moves the class
  through the composition of lower shriek functors by naturality. Then
  `lowerShriekComp_dualizingComplexComp_counit_aux` of weil-conjectures
  relates the dualizing comparisons to the exceptional counits.

## Transfer of a multiple through a cartesian square

Now let \(X\) and \(X'\) be quasi-compact and proper over \(k\).

- `supportedTranspose_eq_nsmul_pushforward`: let \(b\) be a rational point of
  \(X\) that is surjective on underlying spaces. Let
  \(\xi : f_! \mathbf 1_X \to K_Y\) and
  \(\zeta : (f \circ b)_! \mathbf 1 \to K_Y\). If the integral of the section
  of \(\xi\) is \(n\) times the integral of the section of \(\zeta\), then
  \(\xi\) is `properSupportComparison b f` followed by \(n \zeta\). This holds
  because \(b\) is a proper universal homeomorphism. The integral is then
  injective by `BorelMooreSection.integral_injective` of weil-conjectures, and
  proper pushforward preserves the integral.
- `integral_supportedPullback_eq_nsmul_of_reduction`: let a cartesian square
  \(g' : X' \to X\), \(f' : X' \to Y'\) over \(f\) and \(g : Y' \to Y\) be given,
  with a rational point \(b'\) of \(X'\) lying over \(b\) in a cartesian
  square. Let \(\nu : g^* K_Y \to K_{Y'}\) be any coefficient map. If the
  integral relation of the previous item holds, the same multiple \(n\)
  relates the integrals after pulling \(\xi\) and \(\zeta\) back with
  `supportedClassPullback` and composing with \(\nu\). Here \(\zeta\) is pulled
  back along the pasted square for \(b'\). The proof uses
  `supportedClassPullback_properSupportComparison` (module
  `SupportedClassPullback`), the pushforward formula above and invariance of
  the integral under proper pushforward.
