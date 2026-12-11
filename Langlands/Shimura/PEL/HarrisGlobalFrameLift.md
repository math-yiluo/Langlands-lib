# Integral full-level lifts at a point, and integral frames at auxiliary primes

This module has two parts. Both concern integral \(\ell\)-adic Weil frames
(`HasIntegralPrimeFrame`, in `Langlands/Shimura/PEL/PrimeWeilFrameLift.lean`)
as they occur in the moduli problem for the Harris order.

## Full-level lifts at one geometric point

Namespace `Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple`.

The module `Langlands/Shimura/PEL/HarrisAwayFrameIntegralLift.lean` proves
`hasIntegralFullLevelLift_of_hasIntegralPrimeFrame`. Over a connected locally
Noetherian base, it turns integral \(\ell\)-adic frames for the reference
lattice at every retained place, together with an \(\ell_0\)-adic frame that
reduces to the sections of an ordered full level `F`, into an integral lift of
`F` (`HasIntegralFullLevelLift`). This module removes the connectedness
hypothesis.

- `hasIntegralFullLevelLift_of_hasIntegralPrimeFrame_at`: let \(S\) be locally
  Noetherian and \(X\) a prime-local Harris tuple over \(S\) for a datum `Dat`
  with a reference lattice (`Dat.ReferenceLattice`). Let `pol` be an actual
  polarization of degree \(d^2\) with \(d>0\) whose \(p\)-localization is the
  tuple's polarization, where \(d\) is a normalized degree index of the
  datum. Assume the Hodge PEL form is integral on the reference lattice. Let
  \(a\) be a geometric point. Suppose that at \(a\) there is an integral
  \(\ell\)-adic Weil frame for the reference lattice at every retained place.
  Suppose also that at \(a\) the place \(v_0\) has an integral frame that
  reduces at level \(\ell_0^N\) to the sections of `F` at the reference basis
  vectors. Then `F` has an integral lift at \(a\).

Proof. Write \(\Omega\) for the algebraically closed field of \(a\), and
\(a_0\) for the tautological geometric point of \(\operatorname{Spec}\Omega\),
so that \(a_0\) composed with \(a\) is \(a\). Pull \(X\) back along
\(a\colon \operatorname{Spec}\Omega\to S\) (`pullbackOver`). The pulled-back
polarization `pullbackMap pol` is again a polarization
(`P.polarizationBaseChange`), and it has degree \(d^2\)
(`HasDegreeSquare.baseChange`, `HasDegreeSquare.post_iso`). Its
\(p\)-localization is the pulled-back tuple's polarization
(`DualWitness.pullbackPMap_tmul`). The rational action of the pulled-back tuple
is the pullback of the rational action (`rationalAction_pullbackOver`). So
`hasIntegralPrimeFrame_baseChange_iff` and
`hasIntegralPrimeFrameReducingTo_baseChange_iff`
(`Langlands/Shimura/PEL/PrimeWeilFrameBaseChange.lean`) move the frames at
\(a\) to frames at \(a_0\). Since \(\operatorname{Spec}\Omega\) is connected
and Noetherian, `hasIntegralFullLevelLift_of_hasIntegralPrimeFrame` gives a
lift of the pulled-back level at \(a_0\). Finally
`hasIntegralFullLevelLift_pullbackOver_iff`
(`Langlands/Shimura/PEL/HarrisKottwitzPrimeLocalFullLevelLiftLocus.lean`)
turns this lift into one of `F` at \(a\).

## Integral frames at auxiliary primes

Namespace `Langlands.Shimura.CentralSimpleUnitaryData`. Here the CM field
\(K\) has an algebra structure over the imaginary quadratic field \(L\), and
the charts are taken for `harrisCMSection E (algebraMap L K) τ₀`, as in
`IntegralModelAlmostAllPrimesStatement`. Let \(S\) be locally Noetherian, and
let \(X\) be a polarized full-level datum (`PolarizedFiniteLevel.Datum`) over
\(S\) of relative dimension \([E:\mathbb Q]\,n^2\) and polarization degree
\(d^2\). Let \(\alpha\) be an action of the Harris integral order
`D.harrisHodgePELIntegralOrder C` by endomorphisms of \(X\) that satisfies the
Rosati condition: \(\alpha(x^*)\circ\lambda=\lambda\circ\alpha(x)^\vee\) for
every \(x\), where \(\lambda\) is the polarization. Write \(\Lambda\) for the
global integral lattice `D.harrisHodgePELIntegralLattice C`.

- `auxiliaryDatumPrimeFrame`: let \(\ell\) be a prime that satisfies
  `IsAuxiliaryFramePrime D C ℓ`
  (`Langlands/Shimura/PEL/HarrisAuxiliaryPrimeFrames.lean`), does not divide
  \(d\), and is invertible on \(S\). At every geometric point \(a\), this is an
  \(\ell\)-adic Weil frame for the rational Harris action
  `D.harrisHodgePELRationalAction C X.abelian α` and the polarization. The
  frame comes with the proof that the preimage of the integral \(\ell\)-adic
  Tate image is the \(\mathbb Z_\ell\)-span of \(\Lambda\). It is the
  Library's `auxiliaryPrimeFrame`. Its hypotheses are supplied as follows.
  - \(K\) is a CM field by `IsCMField.ofCMExtension E K`.
  - The polarization is a prime-to-\(\ell\) quasi-isogeny, by
    `isPrimeToPQuasiIsogeny_of_hasConstantDegree`, because \(d^2\) is prime to
    \(\ell\).
  - The rational action is compatible with the involution, by
    `rationalAction_involutionCompatible_of_integralBasis`. Its basis
    equations come from the Rosati condition at \(x=b_k^*\), since the
    involution of the order is involutive.
  - The order acts through \(\ell\)-localized endomorphisms, namely
    `endToEndP ℓ` of \(\alpha\), by `harrisHodgePELRationalAction_coe` and
    `endPToEnd0_endToEndP`.
- `hasIntegralPrimeFrame_of_isAuxiliaryFramePrime`: under the same hypotheses,
  `HasIntegralPrimeFrame` holds at \(\ell\) for \(\Lambda\) at every geometric
  point.
- `hasIntegralPrimeFrame_of_forall_mem`: let \(T'\) be a finite set of primes.
  Suppose that at the primes of \(T'\), every geometric point carries an
  integral \(\ell\)-adic frame for \(\Lambda\). This is the first half of
  `GlobalFrameCondition` (`Langlands/Shimura/PEL/HarrisGlobalModuliPoints.lean`)
  with lattice \(\Lambda\). Suppose also that every prime outside \(T'\)
  satisfies `IsAuxiliaryFramePrime` and does not divide \(d\). Then every
  prime invertible on \(S\) has an integral \(\ell\)-adic frame for
  \(\Lambda\) at every geometric point.

## Origin

Kottwitz (*Points on some Shimura varieties over finite fields*, J. Amer.
Math. Soc. 5 (1992), §5) defines prime-to-\(p\) level structures through
similitudes \(V\otimes\mathbb A_f^p\to H_1(A_s,\mathbb A_f^p)\). Such a
similitude has components at every \(\ell\ne p\). For all but finitely many
\(\ell\) the lattice is self-dual at \(\ell\) and the \(\ell\)-adic span of the
order contains the integral matrices in suitable charts. At such \(\ell\) an
integral \(\ell\)-adic similitude needs no separate condition.
The second part of this module gives that automatic existence for actual
polarized data with an action of the Harris order. The first part is the
reduction to geometric points that this formulation permits. The arguments
are this module's own assembly of Library results.
