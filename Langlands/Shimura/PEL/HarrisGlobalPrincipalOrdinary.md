# Global moduli conditions over a prime-local base

Namespace `Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum`.

This module compares, over a base scheme over
\(\mathcal O_K\otimes\mathbb Z_{(p)}\), the conditions that the global moduli
problem for the Harris order imposes on an action (`GlobalModuliCondition`, in
`Langlands/Shimura/PEL/HarrisGlobalModuliPoints.lean`) with the conditions of
Kottwitz's moduli problem at \(p\) on the corresponding prime-local tuple
[Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer.
Math. Soc. 5 (1992), §5]. It is the part of the comparison of the two moduli
problems that concerns the action of the order, the frames and the level
structure; the underlying polarized data are the same on both sides.

## Setting

Let `Dat` be a prime-local datum for the Harris PEL datum whose
\(\mathbb Z_{(p)}\)-order is the \(\mathbb Z_{(p)}\)-span of the Harris order
\(\mathfrak O\) (`hOrder`), let \(T_0\) be a finite set of finite places of
\(K\) none of which lies over \(p\) (`hp`), and let `f` be a polynomial with
\(T_0\)-integral coefficients whose image in \(\mathcal O_K\)-coefficients is
the reflex determinant polynomial of the integral basis (`hf`). The module
`Langlands/Shimura/PEL/HarrisGlobalLocalCompatibility.lean` builds from these
the prime-local datum `Dat.withIntegralBasis hOrder hp f hf`, written
\(\mathrm{Dat}'\) below, whose integer order is \(\mathfrak O\)
(`integerOrder_withIntegralBasis`), the identification
`integerOrderEquivHarris` of its integer order with \(\mathfrak O\), and the
equivalence `compatibleIntegerOrderAction_withIntegralBasis_iff` between the
global compatibility conditions on an action of \(\mathfrak O\) (over the
\(T_0\)-integers, through `integerToPrimeLocal`) and the prime-local
compatibility conditions on the corresponding action of the integer order of
\(\mathrm{Dat}'\).

## The Harris lattice as reference lattice

- `harrisReferenceLattice`: for any prime-local datum whose integer order lies
  in \(\mathfrak O\), the integral Harris lattice
  `D.harrisHodgePELIntegralLattice C` is a reference lattice
  (`ReferenceLattice`, in
  `Langlands/Shimura/PEL/HarrisKottwitzPrimeLocalReferenceLattice.lean`): it
  is a full lattice, it is preserved by \(\mathfrak O\)
  (`harrisHodgePELIntegralOrder_mul_mem_integralLattice`), hence by the
  integer order, and the Hodge PEL form is integral on it
  (`harrisHodgePELIntegralLattice_isInteger`).
- `withIntegralBasisReferenceLattice`: this reference lattice for
  \(\mathrm{Dat}'\). The rest of the file uses it as a local instance, so the
  reference lattice of \(\mathrm{Dat}'\) is the integral Harris lattice; this
  holds by definition (`referenceLattice_withIntegralBasis`). The declaration
  is not an instance outside this file.

## Transport of actions

- `comp_integerOrderEquivHarris_comp_symm` and
  `comp_integerOrderEquivHarris_symm_comp`: composing a ring homomorphism with
  `integerOrderEquivHarris` and then with its inverse, in either order, gives
  back the homomorphism.
- `rationalAction_tupleOfOrdinary_withIntegralBasis`: let \(X\) be a polarized
  datum over a locally Noetherian scheme over
  \(\mathcal O_K\otimes\mathbb Z_{(p)}\), of degree \(d^2\) with \(d\) prime to
  \(p\), and let \(i\) be an action of the integer order of \(\mathrm{Dat}'\)
  on \(X\) satisfying the prime-local compatibility conditions. The rational
  action of the prime-local tuple `tupleOfOrdinary X hdp i hi`
  (`Langlands/Shimura/PEL/HarrisKottwitzPrimeLocalOrdinaryTuple.lean`) is the
  rational Harris action `D.harrisHodgePELRationalAction C X.abelian` of the
  action \(i\circ e^{-1}\) of \(\mathfrak O\), where \(e\) is
  `integerOrderEquivHarris`.

  Proof. By `harrisHodgePELRationalAction_unique` it suffices to compare the
  two on \(x\in\mathfrak O\). Such an \(x\) is the image in the order of
  \(e^{-1}(x)\) (`coe_integerOrderEquivHarris_symm`), so the rational action of
  the tuple at \(x\) is the image of the tuple's action at it
  (`rationalAction_order`). The tuple's action is the localized integer-order
  action of \(i\), which on the image of \(e^{-1}(x)\) is
  `endToEndP p X.abelian (i (e⁻¹ x))`
  (`localizedIntegerOrderAction_apply_inclusion`); its image in
  \(\operatorname{End}^0\) is the rationalization of \(i(e^{-1}(x))\)
  (`endPToEnd0_endToEndP`).

## The comparison

Fix a retained place \(v_0\) with prime \(\ell_0\), an exponent \(N\), a finite
set \(T'\) of primes, and let \(b\) be the reference basis of the integral
Harris lattice: the vectors of `Module.finBasis ℤ` of the reference lattice of
\(\mathrm{Dat}'\), indexed through `finCongr referenceLattice_finrank` (`hb`).
Let \(S\) be a locally Noetherian quasi-separated scheme over
\(\mathcal O_K\otimes\mathbb Z_{(p)}\), viewed over the \(T_0\)-integers
through `integerToPrimeLocal`, and \(X\) a polarized datum over \(S\) of degree
\(d^2\) and full level \(\ell_0^N\), with \(d\) prime to \(p\).

- `exists_hasIntegralFullLevelLift_of_globalModuliCondition`: assume moreover
  \(d>0\), that \(d\) is a normalized degree index of \(\mathrm{Dat}'\)
  (`IsNormalizedDegreeIndex`), and that every prime outside \(T'\) is an
  auxiliary frame prime (`IsAuxiliaryFramePrime`) not dividing \(d\). If an
  action \(\alpha\) of \(\mathfrak O\) on \(X\) satisfies
  `GlobalModuliCondition` for the lattice `D.harrisHodgePELIntegralLattice C`,
  the set \(T'\) and the basis \(b\), then \(\alpha\circ e\) satisfies the
  prime-local compatibility conditions (`CompatibleIntegerOrderAction`), and
  the full level of \(X\) has an integral lift (`HasIntegralFullLevelLift`)
  for the resulting tuple `tupleOfOrdinary` at every geometric point.

  Proof. The compatibility conditions come from
  `compatibleIntegerOrderAction_withIntegralBasis_iff`. Fix a geometric point
  \(a\). By `rationalAction_tupleOfOrdinary_withIntegralBasis` and
  `comp_integerOrderEquivHarris_comp_symm`, the rational action of the tuple is
  the rational Harris action of \(\alpha\). The lift is then
  `hasIntegralFullLevelLift_of_hasIntegralPrimeFrame_at`
  (`Langlands/Shimura/PEL/HarrisGlobalFrameLift.lean`), applied with the actual
  polarization of \(X\), whose \(p\)-localization is the tuple's polarization
  by definition. Its hypotheses: \(A\) is finite-dimensional over
  \(\mathbb Q\) and nontrivial; the Hodge PEL form is integral on the
  reference lattice (`harrisHodgePELIntegralLattice_isInteger`); at every
  retained place \(v\) there is an integral frame at \(a\), by
  `hasIntegralPrimeFrame_of_forall_mem` (same module) from the frames at the
  primes of \(T'\) in `GlobalModuliCondition` and the hypothesis on the primes
  outside \(T'\), the prime of \(v\) being invertible on \(S\)
  (`placePrime_pow_isUnit`); and the frame at \(v_0\) reducing to the sections
  of the level of \(X\) at \(b\) is the last condition of
  `GlobalModuliCondition`.

- `globalModuliCondition_of_hasIntegralFullLevelLift`: assume instead that the
  primes of \(T'\) are prime to \(p\). If an action \(i\) of the integer order
  of \(\mathrm{Dat}'\) on \(X\) satisfies the prime-local compatibility
  conditions and the full level of \(X\) has an integral lift for
  `tupleOfOrdinary X hdp i hi` at every geometric point, then \(i\circ e^{-1}\)
  satisfies `GlobalModuliCondition` for the same lattice, \(T'\) and \(b\).

  Proof. The compatibility conditions come from
  `compatibleIntegerOrderAction_withIntegralBasis_iff` and
  `comp_integerOrderEquivHarris_symm_comp`. The rational action of the tuple is
  the rational Harris action of \(i\circ e^{-1}\)
  (`rationalAction_tupleOfOrdinary_withIntegralBasis`). A prime
  \(\ell\in T'\) is prime to \(p\), so it is the prime of a retained place
  \(v\) (`placeAwayPrimeEquiv`). At a geometric point \(a\), an integral away
  frame lifting the full level of \(X\) restricts to an integral frame at
  \(v\) (`AwayFrame.hasIntegralPrimeFrame`), and its frame at \(v_0\) reduces
  to the sections of the level at the reference basis
  (`AwayFrame.hasIntegralPrimeFrameReducingTo`), both in
  `Langlands/Shimura/PEL/HarrisAwayFrameIntegralRestriction.lean`.

- `globalModuliConditionEquiv`: under the hypotheses of both results, the
  actions \(\alpha\) of \(\mathfrak O\) on \(X\) satisfying
  `GlobalModuliCondition` correspond, by \(\alpha\mapsto\alpha\circ e\) with
  inverse \(i\mapsto i\circ e^{-1}\), to the actions \(i\) of the integer
  order of \(\mathrm{Dat}'\) satisfying the prime-local compatibility
  conditions for which the full level of \(X\) has an integral lift for
  `tupleOfOrdinary` at every geometric point.
