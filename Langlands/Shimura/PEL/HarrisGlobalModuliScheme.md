# The global Harris moduli scheme over the \(T_0\)-integers

Let \(K\) be the CM field of the Harris datum, \(T_0\) a finite set of finite
places of \(K\), and \(\mathcal O_{K,T_0}\) the ring of \(T_0\)-integers. Let
\(\mathfrak O\) be the Harris order (`harrisHodgePELIntegralOrder`) in the
algebra \(A\), and \(f\) a polynomial over \(\mathcal O_{K,T_0}\) in the
integral basis of \(\mathfrak O\), used for the Lie determinant condition. This
module builds a scheme over \(\mathcal O_{K,T_0}\) from a fine moduli scheme of
polarized abelian schemes with full level structure. It shows that this scheme
is locally of finite type and quasi-compact over \(\mathcal O_{K,T_0}\).

## Two general facts

`Langlands.Global.integer_isNoetherianRing` makes the Noetherianity of the
\(T_0\)-integers, from the Library's `adelicSIntegersNoetherian`, an instance.

`Langlands.AlgebraicGeometry.quasiCompact_clopens_ι`: if an open subset \(U\) of
a scheme \(Y\) is also closed, the inclusion of the open subscheme \(U\) is
quasi-compact. The inclusion is an open embedding with closed range, hence a
closed embedding, hence a proper map of spaces, and preimages of compact sets
under it are compact.

## The construction

Fix a prime \(\ell_0\), an exponent \(k\), integers \(g\) and \(d>0\), and an
`AffineFineModuli` \(M\) over \(\mathcal O_{K,T_0}\) for polarized full-level
data of dimension \(g\), polarization of degree \(d^2\) and level
\(\ell_0^k\). Such an \(M\) is a quasi-compact quasi-projective scheme over
\(\mathcal O_{K,T_0}\) with a universal datum \(a_M\), whose pullbacks classify
these data on locally Noetherian tests (the Library's `exists_affineFineModuli`
gives one when \(\ell_0^k\) is large and invertible).

- `actionScheme` is the compatible action scheme \(Z\) over \(M\)
  (`globalRelativeActionLocus`) of the abelian scheme of \(a_M\), with its dual
  witness and polarization. It is built on the cubic-graph representation
  `Datum.cubicGraphEndomorphismRepresentation` of the relative endomorphisms.
  It is locally Noetherian and locally of finite type over \(M\). It is
  quasi-compact over \(M\) by `quasiCompact_globalRelativeActionLocus_cubic`
  (module `HarrisGlobalActionLocusBaseChange`).
- `actionDatum` is the pullback of \(a_M\) to \(Z\). `universalAction` is the
  action of \(\mathfrak O\) on its abelian scheme that corresponds to the
  identity of \(Z\) under `globalRelativeActionLocusHomEquiv`.
  `universalAction_compatible` says that this action satisfies the two
  conditions of `GlobalCompatibleAction`: compatibility with the involution of
  \(\mathfrak O\) and the polarization, and the Lie determinant condition for
  \(f\). `universalRationalAction` is its unique extension to a
  \(\mathbb Q\)-algebra homomorphism from \(A\) to the rational endomorphisms
  (`harrisHodgePELRationalAction`).
- Fix a lattice `Lat` in \(A\), a finite set \(T'\) of primes, vectors
  \(b_1,\dots,b_{2g}\in A\) and the finite Weil transition input
  `compatibility`. `liftLocus` is an open and closed subset of \(Z\). It is the
  intersection of the following loci of the module `PrimeWeilFrameLiftLocus`.
  For each \(\ell\in T'\), `primeFrameLiftLocus` is the locus where the
  universal abelian scheme carries an \(\ell\)-adic Weil frame for the
  Hermitian form `harrisHodgePELForm` that is integral for `Lat`. For
  \(\ell_0\), `primeFrameReducingLiftLocus` is the locus where it carries an
  \(\ell_0\)-adic frame that is integral for `Lat` and, modulo \(\ell_0^k\),
  sends \(b_1,\dots,b_{2g}\) to the universal level sections. Each of these
  conditions is imposed at every geometric point of the locus.
- `scheme` is the open subscheme `liftLocus` of \(Z\), regarded over
  \(\mathcal O_{K,T_0}\) through \(Z\to M\to\operatorname{Spec}\mathcal
  O_{K,T_0}\).

`scheme_locallyOfFiniteType`: the open immersion, \(Z\to M\) and
\(M\to\operatorname{Spec}\mathcal O_{K,T_0}\) are each locally of finite type.
`scheme_quasiCompact`: the inclusion of the open and closed locus, \(Z\to M\)
and \(M\to\operatorname{Spec}\mathcal O_{K,T_0}\) are each quasi-compact.
`scheme_isLocallyNoetherian` follows because \(\mathcal O_{K,T_0}\) is
Noetherian.

This module constructs the scheme and proves these finiteness properties. It
does not describe its points as a moduli problem.

## Source

Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math.
Soc. 5 (1992), §5, printed pp. 391–392. Kottwitz represents the moduli problem
with small level relatively over Mumford's moduli space of polarized abelian
schemes with level structure, and deduces that it is of finite type. This module
carries out the analogous construction over the \(T_0\)-integers. The level
condition is imposed through integral prime-adic Weil frames at the finitely
many primes of \(T'\) and at \(\ell_0\). This formulation is derived; it does
not appear in the source.
