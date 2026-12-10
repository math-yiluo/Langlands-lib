# Away levels of `ℓ`-adic frames reducing to global torsion sections

`Langlands/Shimura/PEL/HarrisAwayFrameCongruence.lean` builds away level
structures (`awayLevelOfEvaluation`) of an integral Harris tuple \(X\) from
\(\ell\)-adic frames whose \(\ell_0\)-adic values have integral lifts with
equal level-\(\ell_0^N\) coordinates after transport along finite étale
paths. This module supplies that hypothesis when the level-\(\ell_0^N\)
coordinates are the values of torsion sections defined over the whole base
\(S\). Such sections are carried to each other by path transport (the
Library's `HarrisPolarizedWeilLevel.levelTransport_levelRestrict_global`).

Throughout, \(p\) is prime, \(X\) is an integral Harris tuple over a scheme
\(S\) over `PrimeLocalRingOfIntegers K p`, a retained place \(v\) is an
element of `PrimeToFinitePlace p`, and \(\ell=\) `placePrime p v`.

- `X.levelAt a k σ`: for a geometric point \(a\) of \(S\) and a
  level-\(k\) torsion section \(\sigma\) of the tuple's abelian scheme over
  \(S\) (an element of `Level X.abelian.toGrp (Over.mk (𝟙 S)) k`), its value
  at \(a\) (`levelRestrict` along \(a\to S\)).
- `evaluation_transport_of_levelAt v N c z σ hz`: let \(c\) be a finite
  étale path from \(a\) to \(a'\) and \(z\) an integral \(\ell\)-adic Tate
  vector at \(a\) whose level-\(\ell^N\) coordinate is `X.levelAt a _ σ`.
  Then the level-\(\ell^N\) coordinate of the transport of \(z\) along \(c\)
  is `X.levelAt a' _ σ`. The level coordinate of the transport is the finite
  transport `Tate.levelTransport` of the level coordinate, by definition of
  the integral transport. The finite transport carries the value at \(a\) of
  a section over \(S\) to its value at \(a'\)
  (`levelTransport_levelRestrict_global`).

The remaining results fix the data of `awayFrameOfGeometric`: an actual
polarization \(\mathrm{pol}\) (`hpol`) with `X.polarization = homToHomP p
pol` that is a prime-to-\(\ell\) quasi-isogeny at almost every retained place
(`hiso`), a full lattice `Lat` of \(A\) on which the Hodge PEL form is
integral (`hint`), and \(\ell\)-adic frames `frame a v` at every geometric
point \(a\) and retained place \(v\). For each frame, the preimage of the
integral \(\ell\)-adic image under `(frame a v).1` is the
\(\mathbb Z_\ell\)-span of `Lat` (`integral a v`). Fix a retained place
\(v_0\) with prime \(\ell_0\), an exponent \(N\), and a function `σ` from the
\(\mathbb Z_{\ell_0}\)-span of `Lat` to level-\(\ell_0^N\) torsion sections
over \(S\). Hypothesis `hlev` asks that at every geometric point \(a\) and
for every \(y\) in the span, `(frame a v₀).1 y` have an integral lift whose
level-\(\ell_0^N\) coordinate is `X.levelAt a _ (σ y)`.

- `awayFrameOfGeometric_congr_of_levelAt v₀ N σ hlev c`: for every finite
  étale path \(c\) from \(a\) to \(a'\) and every \(x\) in
  `awayIntegralSource p Lat`, the transport of the away frame at \(a\)
  applied to \(x\) minus the away frame at \(a'\) applied to \(x\) is
  \(\ell_0^N\) times an element of the integral away image at \(a'\). It is
  `awayFrameOfGeometric_congr_of_evaluation`. The lifts at \(a\) and \(a'\)
  given by `hlev` have equal level coordinates after transport, by
  `evaluation_transport_of_levelAt`.
- `X.awayLevelOfLevelAt hAway compatibility pol hX frame Lat integral hint
  hpol hiso U v₀ N hU σ hlev`: an away level structure `X.AwayLevel hAway
  compatibility U`, for a tame level \(U\) whose elements are, by `hU`,
  exactly the tame points whose right multiplication preserves
  `awayIntegralSource p Lat` and is congruent to the identity on it modulo
  \(\ell_0^N\). It is `awayLevelOfGeometric` with \(k=\ell_0^N\), with
  `hcong` supplied by the previous result. It additionally assumes
  `[FiniteDimensional ℚ A]`, `[Nontrivial A]`, `[QuasiSeparatedSpace S]` and
  `[IsLocallyNoetherian S]`. By `awayLevelOfLevelAt_orbit`, its orbit at a
  geometric point \(a\) is the \(U\)-orbit of the away frame assembled from
  the frames at \(a\).

## Origin

In R. Kottwitz, Points on some Shimura varieties over finite fields,
J. Amer. Math. Soc. 5 (1992), §5, pp. 390–391, a prime-to-\(p\) level
structure on an abelian scheme over a connected base is a \(K^p\)-orbit of
similitudes of the rational away Tate module that is fixed by the
fundamental group. The Library formalizes this as `AwayLevel`. This module
is derived content. It obtains the fundamental-group condition for the
principal congruence level modulo \(\ell_0^N\) of a lattice from \(\ell\)-adic
frames whose reductions modulo \(\ell_0^N\) are given by torsion sections
defined over the whole base. A full level structure in the Library
(`PolarizedFiniteLevel.FullLevel`) is a tuple of such sections. The module does not construct the frames,
the function `σ`, or the lifts in `hlev`.
