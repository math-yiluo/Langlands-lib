# The geometric Gauss line is not a positive shift of the unit

This module has two general statements in the namespace
`AlgebraicGeometry.ProEtale` and two statements about the Gauss line in
the namespace `Langlands.Henniart.Laumon`. For a scheme \(X\) and a
commutative condensed ring \(\Lambda\), \(\Lambda_X\) denotes the
regular module over the condensed coefficient ring
`condensedRingObj Λ X` on the pro-étale site of \(X\), and "in degree
zero" refers to the embedding `DerivedCategory.singleFunctor _ 0` of
module objects into the derived category.

**Pullback of the unit.** Let \(\Lambda\) be any commutative condensed
ring and \(g\colon W\to Y\) any morphism of schemes. The isomorphism
`singleRegularPullbackIso Λ g` identifies the derived-category
pullback of \(\Lambda_Y\) in degree zero with \(\Lambda_W\) in degree
zero. Pullback of module objects is exact, so its extension to derived
categories commutes with the degree-zero embedding
(`Functor.mapDerivedCategorySingleFunctor`), and it preserves the
regular module (`CondensedRing.upperStarObjRegularIso`).

**A positive shift forces the unit to vanish.** Let \(\ell\) be a
prime and \(\Lambda\) the condensed ring of
\(\overline{\mathbf Q}_\ell\). Let \(f\colon U\to S\) be a morphism of
schemes with a compactification \(c\), an open immersion
\(i\colon U\to Z\) followed by a proper morphism \(g\colon Z\to S\).
Let \(N\) be a locally free module object over the coefficient ring on
\(U\), and assume the condition on points of
`eq_zero_of_single_regular_hom_rightDerivedLowerShriek`: for every
point \(y\) of \(U\) there is a point \(y'\) of \(U\) specializing to
\(y\) and a point \(x\) of \(Z\) outside the image of \(i\) such that
\(i(y')\) specializes to \(x\). Let \(m>0\) be an integer and suppose
given an isomorphism
\[
  E\colon (Rg_*\,i_!N)[1]\;\cong\;\Lambda_S[m],
\]
where \(Rg_*\,i_!\) is the compact pushforward
`rightDerivedLowerShriekOfCompactification` for \(c\), applied to
\(N\) in degree zero. Then \(\Lambda_S\) in degree zero is a zero
object of the derived category. This is
`isZero_single_regular_of_shift_iso`.

The proof shows that the inverse of \(E\) is zero. If \(m=1\), the
inverse is the shift of a morphism from \(\Lambda_S\) to the compact
pushforward, because the shift is full, and that morphism is zero by
`eq_zero_of_single_regular_hom_rightDerivedLowerShriek`. If \(m>1\),
the compact pushforward of a module in degree zero lies in degrees
\(\ge 0\) for the standard t-structure, since extension by zero is
exact and \(Rg_*\) is left t-exact
(`Functor.isGE_rightDerivedFunctor_obj`); its shift by one lies in
degrees \(\ge -1\), while \(\Lambda_S[m]\) lies in degrees
\(\le -m<-1\), so every morphism from the latter to the former is
zero. In both cases the identity of \(\Lambda_S[m]\) factors through
the zero morphism, so \(\Lambda_S[m]\) is zero, and so is
\(\Lambda_S\).

**The Gauss line.** For the remaining two statements let \(k\) be a
finite field, \(\ell\) a prime different from the characteristic of
\(k\), \(n>0\) an integer with a chosen primitive \(n\)-th root of
unity in \(k\), \(\chi\) a character of \(\mathbf Z/n\) with values in
\(\overline{\mathbf Q}_\ell\), which may be trivial, and \(\psi\) a
nontrivial additive character of \(k\) with values in
\(\overline{\mathbf Q}_\ell\). On the punctured line
`fourierPuncturedLine k` let \(\mathcal K_\chi\) be the Kummer line
`kummerLine` and \(\mathcal L_\psi\) the Artin–Schreier line of the
coordinate, `puncturedArtinSchreierLine`.

The tensor product \(\mathcal K_\chi\otimes\mathcal L_\psi\) is locally
free (`isLocallyFree_gaussIntegrand`). The Kummer line is locally free
by `isLocallyFree_kummerLine`. The Artin–Schreier line is lisse of
rank one by `condensedArtinSchreierSheafOf_lisse_local_model` of the
dependency, which uses that the character is nontrivial, and a lisse
module object is locally free. The tensor product of two locally
finitely presented module objects is locally finitely presented, and
on a Noetherian scheme a locally finitely presented module object over
this coefficient ring is locally free
(`isLocallyFree_of_isLocallyFinitelyPresented_of_noetherianSpace`).

Let \(\bar k\) be `AlgebraicClosure k`, let
\(\pi\colon\operatorname{Spec}\bar k\to\operatorname{Spec}k\) be the
morphism of the algebra map, and let \(G\) be the arithmetic Gauss
line `gaussLine k ℓ n hζ₀ χ ψ`, the compact pushforward of
\(\mathcal K_\chi\otimes^{L}\mathcal L_\psi\) along the structure
morphism of the punctured line, shifted by one. The theorem
`gaussLine_geometric_shift_le` states: if \(m\) is an integer with an
isomorphism
\[
  e\colon L\pi^*G\;\cong\;\Lambda_{\operatorname{Spec}\bar k}[m]
\]
and \(\Lambda_{\operatorname{Spec}\bar k}\) in degree zero is not a
zero object, then \(m\le 0\). Both hypotheses are part of the
statement; the module proves neither the existence of such an
isomorphism nor that the regular module over \(\bar k\) is nonzero.

The proof assumes \(m>0\) and applies the general statement over the
geometric fibre \(\bar S\) of \(\operatorname{Spec}k\), the base
change `Scheme.Hom.geometricFiber` of the identity, which is
isomorphic to \(\operatorname{Spec}\bar k\) by a projection
\(q\colon\bar S\to\operatorname{Spec}\bar k\) with \(\pi\circ q\) equal
to the projection \(p_S\colon\bar S\to\operatorname{Spec}k\). Two descriptions of the pullback of \(G\)
along \(p_S\) are compared.

- Pulling \(e\) back along \(q\) and using the composition isomorphism
  `leftDerivedUpperStarComp`, the comparison of derived pullback with
  the extension of the exact pullback to derived categories
  (`leftDerivedUpperStarIsoMapDerivedCategory`), compatibility with
  shifts and `singleRegularPullbackIso` gives
  \(p_S^*G\cong\Lambda_{\bar S}[m]\).
- Since the Kummer line is locally free, the derived tensor product of
  the two lines in degree zero is their tensor product in degree zero
  (`IsLocallyFree.singleFunctorTensorObjIso`), so \(G\) is the shift by
  one of the compact pushforward of \(\mathcal K_\chi\otimes\mathcal
  L_\psi\) in degree zero. Base change for the compactification
  `puncturedLineCompactification k`
  (`rightDerivedLowerShriekGeometricFiberIso` of the dependency)
  identifies \(p_S^*G\) with the shift by one of the compact
  pushforward, for the base-changed compactification, of the pullback
  \(N\) of \(\mathcal K_\chi\otimes\mathcal L_\psi\) to the geometric
  punctured line. This \(N\) is locally free as a pullback of a locally
  free module object.

The condition on points for the base-changed compactification is
`puncturedLine_geometricFiber_specializes` of the module
`GeometricPuncturedLine`. So `isZero_single_regular_of_shift_iso`
gives that \(\Lambda_{\bar S}\) in degree zero is zero. Pulling back
along the inverse of \(q\) and using `singleRegularPullbackIso` once
more, \(\Lambda_{\operatorname{Spec}\bar k}\) in degree zero is zero,
against the hypothesis.

In Laumon 1987, Proposition (1.4.3.2)(i), p. 150, the vanishing of
\(H^0_c\) of the lisse sheaf \(\mathcal K_\chi\otimes\mathcal L_\psi\)
on the punctured line over an algebraic closure is one step in showing
that the cohomology is concentrated in degree one, for \(\chi\) and
\(\psi\) nontrivial. The theorem above is the consequence of that
vanishing for a complex already known to be a shift of the unit. This
module proves no rank statement and no concentration statement for the
Gauss line.
