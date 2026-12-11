# Integral away frames assembled from integral `ℓ`-adic frames

Fix a prime \(p\), a prime-local Harris datum `Dat` at \(p\) with a chosen
reference lattice \(\Lambda\subset A\) (the class `Dat.ReferenceLattice`), and
a prime-local Harris tuple \(X\) over an \(S\)-scheme with a geometric point
\(a\). Write \(v\) for a retained place (`PrimeToFinitePlace p`) and
\(\ell=\) `placePrime p v` for its prime. Let
`pol : X.abelian ⟶ X.dualWitness.dual P` be an actual polarization whose
prime-to-\(p\) image is the tuple's polarization
(`hX : X.polarization = homToHomP p pol`), and let \(\psi\) be the Hodge PEL
form `D.harrisHodgePELForm C`.

The module `Langlands/Shimura/PEL/HarrisAwayFrameIntegralRestriction.lean`
restricts an integral away frame (`AwayFrame.IsIntegral`) to \(\ell\)-adic
Weil frames integral for \(\Lambda\) at every retained place
(`HasIntegralPrimeFrame`). It also shows that a lift of an ordered full level
of level \(\ell_0^N\) (`AwayFrame.LiftsFullLevel`) gives an \(\ell_0\)-adic
frame that reduces to the sections of the level
(`HasIntegralPrimeFrameReducingTo`). This module proves a converse over a
connected locally Noetherian base, when `pol` has the degree prescribed by the
datum and \(\psi\) is integral on \(\Lambda\). Under these hypotheses such
\(\ell\)-adic frames assemble into an away frame that is integral and lifts
the full level, so the full level has an integral lift at \(a\)
(`HasIntegralFullLevelLift`, in
`Langlands/Shimura/PEL/HarrisKottwitzPrimeLocalFullLevelLiftLocus.lean`).

The assembly is the Library's `awayFrameOfGeometric`
(`Langlands/Shimura/PEL/HarrisAwayFrameTuple.lean`), applied with the
lattice \(\Lambda\). Its lattice condition comes from the integrality of the
\(\ell\)-adic frames. Its twist condition comes from the degree of `pol`, by
`AwayFrame.isIntegral_of_hasDegreeSquare`
(`Langlands/Shimura/PEL/HarrisAwayFrameTwistNormalization.lean`).

All results are in the namespace
`Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple`.

## Prime-to-`ℓ` at almost all places

- `eventually_isPrimeToPQuasiIsogeny_of_hasDegreeSquare`: over a locally
  Noetherian base, a polarization `pol` of degree \(d^2\) with \(d>0\)
  (`HasDegreeSquare pol d`) has prime-to-\(\ell\) image
  `homToHomP ℓ pol` that is a quasi-isogeny (`IsPrimeToPQuasiIsogeny`) at
  all but finitely many retained places.

  Proof: distinct retained places lie over distinct primes
  (`placePrime_injective`), so only finitely many places have \(\ell\le d\).
  For the others, \(\ell\nmid d\), so \(d^2\) is prime to \(\ell\). An
  isogeny of constant degree prime to \(\ell\) is a prime-to-\(\ell\)
  quasi-isogeny (`isPrimeToPQuasiIsogeny_of_hasConstantDegree`).

## The assembled away frame

The following results assume that \(A\) is finite-dimensional over
\(\mathbb Q\) and nonzero. They take the hypotheses of
`awayFrameOfGeometric` with lattice \(\Lambda\):

- `frame v`, an \(\ell\)-adic Weil frame for `Rationalization.ofHom pol` at
  every retained place, with `integral`: `frame v` carries the
  \(\mathbb Z_\ell\)-span of \(\Lambda\) exactly onto the integral
  \(\ell\)-adic Tate image;
- `hint`: \(\psi\) is integer-valued on \(\Lambda\);
- `hpol`: `pol` is a polarization;
- `hiso`: `homToHomP ℓ pol` is a prime-to-\(\ell\) quasi-isogeny at all but
  finitely many places.

Write \(\eta\) for `X.awayFrameOfGeometric hAway compatibility a pol hX frame
Dat.referenceLattice integral hint hpol hiso`.

- `awayFrameOfGeometric_mem_lattice_iff`: a vector \(w\) of the rational away
  Tate module lies in the lattice `η.lattice` exactly when it is the image of
  an integral away Tate vector of \(X\). Proof: write \(w=\eta(y)\). Then
  \(w\in\) `η.lattice` iff \(y\) lies in the away span of \(\Lambda\)
  (`AwayFrame.apply_mem_lattice_iff`), iff \(y\) lies in
  `awayIntegralSource p Λ`
  (`mem_awayReferenceLattice_iff_mem_awayIntegralSource`), iff \(\eta(y)\)
  lies in the integral away image (`awayFrameOfGeometric_mem_iff`), iff
  \(\eta(y)\) is the image of an integral away Tate vector
  (`mem_awayIntegralImage_iff_exists`).
- `awayFrameOfGeometric_isIntegral`: assume in addition that \(S\) is
  connected and locally Noetherian, that `pol` has degree \(d^2\) with
  \(d>0\), and that \(d\) is a normalized degree index of the datum
  (`Dat.IsNormalizedDegreeIndex P hAway compatibility d`). Then
  `η.IsIntegral`. This is `AwayFrame.isIntegral_of_hasDegreeSquare` applied
  to the previous result.
- `awayFrameOfGeometric_liftsFullLevel`: assume `η.IsIntegral`. Let \(v_0\)
  be a retained place with prime \(\ell_0\), \(N\in\mathbb N\), and \(F\) an
  ordered full level of level \(\ell_0^N\) on `X.abelian`. Suppose that
  `frame v₀` reduces at level \(\ell_0^N\) to the sections `F.sections` at
  the vectors \(b_i\) (`PrimeWeilHom0Frame.ReducesTo`). Here \(b_i\) is the
  basis vector `Module.finBasis ℤ Dat.referenceLattice` with index
  `(finCongr Dat.referenceLattice_finrank).symm i`, for `i : Fin (2 * g)`.
  Then \(\eta\) lifts \(F\) with level index \(\ell_0^N\)
  (`AwayFrame.LiftsFullLevel`).

  Proof: the residue class with standard coordinates \(e_i\) is the class of
  the away basis vector \(1\otimes b_i\)
  (`orderedAwayReferenceResidueCoordinates_symm_single`). Let \(z\) be the
  integral away Tate vector with rational image \(\eta(1\otimes b_i)\)
  (`integralRealization_referenceLatticeEquiv`), and \(z_{\ell_0}\) its
  \(\ell_0\)-adic component (`PrimeComparison.awayToPrime`). The rational
  image of \(z_{\ell_0}\) is the \(\ell_0\)-adic coordinate of
  \(\eta(1\otimes b_i)\) (`rationalToPrime_toRational`). By
  `tateEval_awayFrameOfGeometric`, that coordinate is
  `frame v₀ (1 ⊗ b_i)`. The reduction hypothesis gives an integral
  \(\ell_0\)-adic vector with the same rational image whose level-\(\ell_0^N\)
  reduction is the \(i\)-th section of \(F\). The integral \(\ell_0\)-adic
  Tate module embeds in its rationalization
  (`GroupScheme.Tate.PrimeAdic.toRational_injective`), so this vector is
  \(z_{\ell_0}\). The reduction of \(z_{\ell_0}\) is the value of the level
  reduction map of the integral realization at the class of \(1\otimes b_i\),
  which is the condition in `LiftsFullLevel`.

## Integral lifts from integral `ℓ`-adic frames

Let `hframe` give, at every retained place \(v\), an \(\ell\)-adic Weil frame
integral for \(\Lambda\) at \(a\) (`HasIntegralPrimeFrame`). Let `hred` give,
at \(v_0\), one that moreover reduces at level \(\ell_0^N\) to sections
\(w_i\) at the vectors \(b_i\) (`HasIntegralPrimeFrameReducingTo`).

- `integralPrimeFrames hframe v₀ N w hred`: the family of frames chosen from
  `hframe`, with the frame at \(v_0\) replaced by the one chosen from `hred`
  (`Function.update`).
- `integralPrimeFrames_self`: the frame at \(v_0\) is integral for \(\Lambda\)
  and reduces to \(w\).
- `integralPrimeFrames_isIntegralFor`: every frame of the family is integral
  for \(\Lambda\).
- `hasIntegralFullLevelLift_of_hasIntegralPrimeFrame`: let \(S\) be connected
  and locally Noetherian. Let `pol` be a polarization of degree \(d^2\),
  \(d>0\), with \(d\) a normalized degree index of the datum, and let \(\psi\)
  be integer-valued on \(\Lambda\). Given `hframe` and `hred` with
  \(w=\) `F.sections` for an ordered full level \(F\) of level \(\ell_0^N\),
  the full level \(F\) has an integral lift at \(a\)
  (`X.HasIntegralFullLevelLift hAway compatibility k F a` with
  \(k=\ell_0^N\)). The away frame is `awayFrameOfGeometric` for
  `integralPrimeFrames`. The places with prime-to-\(\ell\) failure are
  controlled by `eventually_isPrimeToPQuasiIsogeny_of_hasDegreeSquare`. The
  two previous sections give integrality and the lift.

## Origin

In R. Kottwitz, Points on some Shimura varieties over finite fields,
J. Amer. Math. Soc. 5 (1992), §5, pp. 390–391, a prime-to-\(p\) level
structure is a \(K^p\)-orbit of similitudes
\(V\otimes\mathbb A^p_f\to H_1(A_s,\mathbb A^p_f)\) of skew-Hermitian
\(B\)-modules. The ring \(\mathbb A^p_f\) is the restricted product of the
\(\mathbb Q_\ell\) over the retained places, so such a similitude can be
assembled from \(\ell\)-adic similitudes that are integral for one lattice at
almost all places. This module performs that assembly for the away frames of
the Library's prime-local Harris tuples. It also determines when the result is
integral and lifts a given ordered full level. The use of the degree of the
polarization to normalize the twist is the module's own device; it is derived
content, not a statement from the source.
