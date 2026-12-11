# A moduli problem over S-integers uniform in p

This module proves the Library statement `IntegralUniformModuliStatement`
(`Langlands/Shimura/PEL/HarrisKottwitzIntegralModelBaseChange.lean`) for every
Harris datum. With the Library's `integralGlobalModel_of_uniformModuli`, it then
proves `IntegralGlobalModelStatement`
(`Langlands/Shimura/PEL/HarrisKottwitzIntegralModelAssembly.lean`), which says there is
a model over \(S\)-integers. The model is one scheme \(X\), locally of finite type
and quasi-compact over the \(T_0\)-integers \(\mathcal O_{K,T_0}\) for a finite set
\(T_0\) of finite places of \(K\). For every prime \(p\) not below \(T_0\), its
functor of points, restricted to locally Noetherian schemes over
\(\mathcal O_K\otimes\mathbb Z_{(p)}\), is the integral Harris moduli functor of
Kottwitz [*Points on some Shimura varieties over finite fields*, J. Amer. Math.
Soc. 5 (1992), §5] at a sufficiently small tame level. This is the usual way a
moduli problem defined over \(\mathcal O_K[1/N]\) specializes to the
\(p\)-integral moduli problems for \(p\nmid N\).

## Places and units

Namespace `Langlands.Shimura`; \(K\) is a number field and `FinitePlace K` its
finite places (height-one primes of \(\mathcal O_K\)).

- `exists_finitePlace_natCast_mem hℓ`: for a prime \(\ell\), some finite place
  \(v\) of \(K\) has \(\ell\in v\) (going up from \(\ell\mathbb Z\) along the integral
  extension \(\mathbb Z\subset\mathcal O_K\)).
- `isUnit_natCast_integer hℓ hT`: if \(\ell\neq 0\) and every finite place \(v\)
  with \(\ell\in v\) lies in \(T\), then \(\ell\) is a unit in the \(T\)-integers
  `(T : Set (FinitePlace K)).integer K`: for \(v\notin T\) the \(v\)-adic valuation
  of \(\ell\) is \(1\), so \(\ell^{-1}\) is a \(T\)-integer.
- `placesDividing K a ha` (for \(a\in\mathbb N\), `ha : a ≠ 0`): the finite set of
  finite places \(v\) of \(K\) with \(a\in v\). It is finite by the Library's
  `finite_mem_asIdeal`, and `mem_placesDividing ha` characterizes its elements.
- `exists_finset_forall_natCast_mem B hB`: for a finite set \(B\) of positive
  integers, the finite places containing some element of \(B\) all lie in one finite
  set, namely `placesDividing` of the product of the elements of \(B\).
- `mem_primesBelow_of_forall_natCast_mem hℓ hT`: under the hypothesis of
  `isUnit_natCast_integer`, a prime \(\ell\) lies in `primesBelow K T`.

## The rank of the integral Harris lattice

Namespace `Langlands.Shimura.CentralSimpleUnitaryData`.

- `finrank_harrisHodgePELIntegralLattice D C`: the lattice
  `D.harrisHodgePELIntegralLattice C` has \(\mathbb Z\)-rank
  \(2\,[E:\mathbb Q]\,n^2\) (it is a full lattice in \(A\), and
  \(\dim_{\mathbb Q}A=[E:\mathbb Q]\,[K:E]\,n^2\) with \([K:E]=2\)).

## Main results

Namespace `Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple`.

- `integralUniformModuli D C P h compatibility : IntegralUniformModuliStatement D C P h compatibility`.
- `integralGlobalModel D C P h compatibility : IntegralGlobalModelStatement D C P h compatibility`,
  obtained from the previous theorem by `integralGlobalModel_of_uniformModuli`.

The final target `IntegralModelAlmostAllPrimesStatement` follows from
`IntegralGlobalModelStatement` by the Library's
`integralModelAlmostAllPrimes_of_globalModel`, which also requires the existence
statement `IntegralRepresentabilityExistenceStatement` at every prime and
`IntegralGenericProperStatement`. This module proves neither of those.

## Proof of `integralUniformModuli`

The statement quantifies over a small rational level \(U_0\). The construction does
not depend on \(U_0\), and the splitting hypothesis and the hyperspecial level
`Kp` are not used. Only the hypothesis on the order of the datum is used.

**Global choices** (made once, before \(p\) is given).

1. *Determinant polynomial.* `exists_integer_integralBasisReflexDeterminant` gives a
   finite set \(T_f\) and a polynomial \(f_1\) over the \(T_f\)-integers whose image
   in \(K\) is Kottwitz's reflex determinant polynomial of the integral basis of the
   Harris order.
2. *Auxiliary frame primes.* `exists_finset_isAuxiliaryFramePrime` gives a finite set
   \(T_{\mathrm{aux}}\) of integers such that every prime outside it is an
   auxiliary frame prime (`IsAuxiliaryFramePrime`).
3. *Degree.* `exists_natCard_rightRadicalMod_mul_eq`, applied to the nondegenerate
   integer pairing `D.harrisHodgePELIntegralPairing C`, gives \(n_0>0\) such that
   the right radical of the pairing modulo \(c\,n_0\) has the same number \(M\) of
   elements for every \(c>0\). Put \(d=\max(1,\lfloor\sqrt M\rfloor)\).
4. *Level prime and places.* Take \(\ell_0=3\). Let \(B\) be the set of primes that
   equal \(\ell_0\), lie in \(T_{\mathrm{aux}}\), or divide \(n_0\) or \(d\).
   Choose a finite set \(T_B\) of places containing every place \(v\) with
   \(\ell\in v\) for some \(\ell\in B\), and put \(T_0=T_f\cup T_B\). Every
   \(\ell\in B\) is then a unit in \(\mathcal O_{K,T_0}\) and lies in
   `primesBelow K T₀`. Let \(f\) be the image of \(f_1\) over
   \(\mathcal O_{K,T_0}\) (`numberFieldSIntegersMap`), and let \(T'=B\) as a set of
   `Nat.Primes`. Every prime outside \(T'\) is an auxiliary frame prime and does not
   divide \(d\).
5. *Fine moduli scheme.* With \(g=[E:\mathbb Q]\,n^2\), the Library's
   `largeLevelRepresentability` and `exists_affineFineModuli` give \(N_1\) such
   that for every level \(m\ge N_1\), \(m\ge 3\), invertible in the base, there is a
   fine moduli scheme `AffineFineModuli` over \(\mathcal O_{K,T_0}\) for the
   Library's ordinary polarized full-level moduli problem with dimension \(g\),
   polarization index \(d\) and level \(m\). Take \(N=N_1+c_{g,d}+1\), where
   \(c_{g,d}=(\mathrm{cubicProjectiveDimension}(g,d)+1)\cdot 6^g\,d\,g!\) is the
   rigidity bound required by `globalPrimeLocalLevelFunctorIso`. Then
   \(\ell_0^N>N\) exceeds both \(N_1\) and \(c_{g,d}\). The fine moduli scheme \(M\)
   is the one of level \(\ell_0^N\); its structure map comes from the localization
   \(\mathbb Z[1/\ell_0^N]\to\mathcal O_{K,T_0}\).
6. *The scheme.* With \(b\) the basis of the integral Harris lattice indexed through
   `finrank_harrisHodgePELIntegralLattice`, put
   \(X=\) `GlobalModuli.scheme D C f P ℓ₀ N M hd compatibility (D.harrisHodgePELIntegralLattice C) T' b`.
   This is the Library's open and closed subscheme of the scheme of compatible
   actions of the Harris order on the universal abelian scheme over \(M\),
   satisfying the determinant condition for \(f\), cut out by the existence of
   integral frames at the primes of \(T'\) and at \(\ell_0\). It is locally of
   finite type and quasi-compact over \(\mathcal O_{K,T_0}\) by the Library's
   instances `scheme_locallyOfFiniteType` and `scheme_quasiCompact`. The functor
   \(F\) is its functor of points, and the representing isomorphism is the identity.

**At a prime \(p\) not below \(T_0\).**

7. Since \(\ell_0\) and every element of \(B\) lie in `primesBelow K T₀` and \(p\)
   does not, \(\ell_0\neq p\), every prime of \(T'\) is prime to \(p\), and \(d\)
   and \(n_0\) are prime to \(p\). The place \(v_0\) of \(\mathbb Q\) at \(\ell_0\)
   is retained away from \(p\), and its prime `placePrime p v₀` is \(\ell_0\).
8. Let `Dat.withIntegralBasis hOrder hp f hf` be the datum with the order and lattice
   of `Dat` and the integral basis of the Harris order. Its reference lattice is the
   integral Harris lattice, so its integer pairing is the pairing of step 3, and
   `isNormalizedDegreeIndex_of_natCard_rightRadicalMod` shows that \(d\) is a
   normalized degree index of it.
9. The tame level is \(U=\) `awayPrincipalLevel hAway` of level \(\ell_0^N\) for
   that datum (principal congruence subgroup modulo \(\ell_0^N\) of its reference
   lattice). It is sufficiently small by
   `tameLevelSufficientlySmall_of_awayPrincipalCongruence` with \(q=\ell_0\ge3\)
   and \(w=v_0\).
10. `globalPrimeLocalLevelFunctorIso` identifies the restriction of \(F\) with the
    integral Harris moduli functor of `Dat.withIntegralBasis hOrder hp f hf` at
    \(U\). The inverse of `integralLevelFunctorIsoOf` applied to
    `WithAwayLevel.classTowerPresheafWithBasisIso` then identifies that functor with
    the integral Harris moduli functor of `Dat` at \(U\). The second step only
    changes the basis and determinant polynomial of the order.
