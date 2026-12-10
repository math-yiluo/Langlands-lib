# Away frames of integral Harris tuples from `ℓ`-adic frames at geometric points

This module connects the away Weil frames assembled from \(\ell\)-adic
frames (`Langlands/Shimura/PEL/HarrisAwayFrameGeometric.lean`) with the away
frames and away level structures of an integral Harris tuple
(`Langlands/Shimura/PEL/HarrisKottwitzPrimeToLevel.lean`). It also proves
that transport along finite étale paths preserves the integral parts of
Tate modules. With `awayLevelOfFrames`
(`Langlands/Shimura/PEL/HarrisAwayFrameIntegralOrbit.lean`) this gives
away level structures built from \(\ell\)-adic frames.

## Transport preserves integral parts

- `Langlands.AbelianScheme.Tate.PrimeAdic.rationalTransport_mem_integralImage_iff`:
  let \(A\) be an abelian scheme over \(S\) and \(\ell\) a prime that is a
  unit on \(S\). The rational \(\ell\)-adic transport along a finite étale
  path \(e\) carries the image of the integral \(\ell\)-adic Tate module at
  one geometric point exactly onto the image at the other. The rational
  transport is the \(\mathbb Q_\ell\)-extension of the integral transport,
  and its inverse is the transport along \(e^{-1}\). So both directions map
  integral elements \(1\otimes x\) to integral elements.
- `Langlands.AbelianScheme.Tate.AwayPlace.tateEval_rationalAwayTransport`:
  the \(\ell\)-adic coordinate at a retained place \(v\) of
  `PrimeToFiniteAdeles p` of the away rational transport is the
  \(\ell\)-adic transport of the \(\ell\)-adic coordinate. This is
  `PrimeComparison.rationalAwayToPrime_transport` for
  \(\ell=\) `placePrime p v`.
- `rationalAwayTransport_mem_awayIntegralImage_iff`: away rational
  transport carries `awayIntegralImage` exactly onto `awayIntegralImage`.
  Membership is tested place by place (`mem_awayIntegralImage`), using the
  two previous results.

## Integral Harris tuples

In `HarrisKottwitzPrimeLocalTuple`, \(p\) is prime and \(X\) is an
integral Harris tuple over a scheme \(S\) over the prime-local ring of
integers `PrimeLocalRingOfIntegers K p` of \(K\).

- `placePrime_ne_zero s a v`: at every geometric point \(a\) of \(S\), the
  prime below each retained place is nonzero in the algebraically closed field
  \(\Omega\) of \(a\). It is a unit on \(S\) by `awayIndex_isUnit`, and
  units map to units under \(\Gamma(S)\to\Gamma(\operatorname{Spec}\Omega)
  \cong\Omega\).
- `awayPath_mem_awayIntegralImage_iff`: the path transport `X.awayPath c`
  of the away Tate modules carries the integral away image at \(a\)
  exactly onto the integral away image at \(a'\). This is the previous
  result for `torsionFiniteEtale` and `awayIndex_isUnit`.

From here on \(S\) is quasi-separated. Away frames of \(X\) at \(a\)
(`X.AwayFrame hAway compatibility a`) are similitudes for the Hodge PEL
form \(\psi\) on \(A\) (`harrisHodgePELForm C`, base-changed to
`PrimeToFiniteAdeles p`). The target pairing is the Weil pairing of the
rational homomorphism `homPToHom0 p _ _ X.polarization`.

- `awayFrameOfWeilFrame a pol hX f`: let \(\mathrm{pol}\) be an actual
  homomorphism from `X.abelian` to its dual with
  `hX : X.polarization = homToHomP p pol`. Let \(f\) be an away Weil frame
  (`AwayWeilHom0Frame`) for the rational homomorphism
  `Rationalization.ofHom pol`, the action `X.rationalAction` of \(A\),
  source \(A\) and form \(\psi\). Then \(f\) is an away frame of \(X\)
  with the same underlying map (`awayFrameOfWeilFrame_apply`), because
  `homPToHom0 p _ _ (homToHomP p pol)` is `Rationalization.ofHom pol`
  (`homPToHom0_homToHomP`).

For the rest of the page assume moreover that \(A\) is finite-dimensional
over \(\mathbb Q\) and nonzero.

- `awayFrameOfGeometric a pol hX frame Lat integral hint hpol hiso`: the
  away frame of \(X\) at \(a\) obtained by `awayFrameOfWeilFrame` from
  `AwayFrameFamily.geometricAwayFrame`. Its hypotheses are:
  - `frame v`: an \(\ell\)-adic Weil frame for `Rationalization.ofHom pol`
    at every retained place \(v\);
  - `Lat`: a full \(\mathbb Z\)-lattice in \(A\) on which \(\psi\) is
    integral (`hint`);
  - `integral`: at every retained place, `frame v` carries the
    \(\mathbb Z_\ell\)-span of `Lat` exactly onto the integral
    \(\ell\)-adic Tate image;
  - `hpol`: \(\mathrm{pol}\) is a polarization;
  - `hiso`: at almost every place, \(\mathrm{pol}\) is a prime-to-\(\ell\)
    quasi-isogeny.

  The remaining inputs of `geometricAwayFrame` are supplied as follows:
  \(p\neq0\); `placePrime_ne_zero`; the cofinite form of `integral`;
  nondegeneracy of \(\psi\) (`harrisHodgePELForm_nondegenerate`); and
  \(\psi\neq0\), which follows from nondegeneracy because \(A\) is nonzero.
- `tateEval_awayFrameOfGeometric`: the \(\ell\)-adic coordinate at \(v\)
  of this frame is `frame v` applied to the \(\ell\)-adic coordinate of the
  source (`tateEval_geometricAwayFrame`).
- `awayFrameOfGeometric_mem_iff`: this frame carries the integral away
  source `awayIntegralSource p Lat` exactly onto the integral away image.
  This is `mem_awayIntegralImage_iff_of_tateEval` with the previous
  result and `integral`.

## Away levels from geometric frames

Let \(S\) also be locally noetherian. `awayLevelOfGeometric U Lat k hU pol hX frame integral hint hpol hiso hcong`
is the away level structure `X.AwayLevel hAway compatibility U` given by
the \(U\)-orbits of the frames `awayFrameOfGeometric` at all geometric
points (`awayLevelOfGeometric_orbit`). Its data are:

- `hU`: the elements of the tame level \(U\) are exactly the tame points
  whose right multiplication preserves `awayIntegralSource p Lat` and is
  congruent to the identity on it modulo \(k\);
- `frame a v`, `integral a`: \(\ell\)-adic frames as above at every
  geometric point \(a\), for one polarization \(\mathrm{pol}\) and one
  lattice `Lat`;
- `hcong`: for every finite étale path \(c\) from \(a\) to \(a'\) and every
  \(x\) in the integral away source, the transport of the frame at \(a\)
  applied to \(x\) differs from the frame at \(a'\) applied to \(x\) by
  \(k\) times an element of the integral away image at \(a'\).

It is `awayLevelOfFrames` with \(\Lambda=\) `awayIntegralSource p Lat` and
\(T_a=\) the integral away image at \(a\). The frame condition is
`awayFrameOfGeometric_mem_iff`, and the path condition is
`awayPath_mem_awayIntegralImage_iff`.

## Origin

In R. Kottwitz, Points on some Shimura varieties over finite fields,
J. Amer. Math. Soc. 5 (1992), §5, pp. 390–391, a prime-to-\(p\) level
structure on an abelian scheme \(A\) over a connected base \(S\) is a
\(K^p\)-orbit of similitudes
\(V\otimes\mathbb A^p_f\to H_1(A_s,\mathbb A^p_f)\) of skew-Hermitian
\(B\)-modules at a geometric point \(s\), fixed by \(\pi_1(S,s)\). The
Library formalizes this as `AwayLevel`. This module is derived content.
It produces such level structures from \(\ell\)-adic similitudes at all
\(\ell\neq p\) that are integral for one lattice. The \(\pi_1\)-invariance
appears as the congruence hypothesis `hcong` along finite étale paths;
the module does not derive that hypothesis.
