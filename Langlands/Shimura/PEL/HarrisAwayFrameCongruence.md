# Congruence of away frames modulo `k` from their `ℓ`-adic coordinates

The away level structures `awayLevelOfGeometric` of
`Langlands/Shimura/PEL/HarrisAwayFrameTuple.lean` take as a hypothesis
(`hcong`) that the away frames assembled from \(\ell\)-adic frames are
congruent modulo \(k\) after transport along finite étale paths. This module
reduces that hypothesis to the \(\ell\)-adic places. For \(k=\ell_0^N\), with
\(\ell_0\) the prime below one retained place \(v_0\), it reduces the
hypothesis further to agreement of level-\(\ell_0^N\) coordinates of integral
\(\ell_0\)-adic Tate vectors. Here a retained place \(v\) is an element of
`PrimeToFinitePlace p`, and \(\ell=\) `placePrime p v` is the prime below it.

## Integral images and multiples

- `Langlands.GroupScheme.Tate.PrimeAdic.exists_mem_integralImage_nsmul_mul_eq`:
  for a prime \(p\), let \(I\) be the image of the integral \(p\)-adic Tate
  module in the rational one (`integralImage G T p`, a
  \(\mathbb Z_p\)-submodule). If \(y=a\cdot t\) with \(t\in I\) and \(m\) is
  a natural number prime to \(p\), then \(y=(am)\cdot t'\) for some
  \(t'\in I\). The proof takes \(t'=m^{-1}t\), where \(m\) is a unit of
  \(\mathbb Z_p\) (`PadicInt.norm_natCast_eq_one_iff`).
- `Langlands.Global.PrimeToFiniteAdeleCoordinates.placePrime_injective p`:
  distinct retained places lie over distinct primes.
- `Langlands.GroupScheme.Tate.AwayPlace.exists_mem_awayIntegralImage_nsmul_eq`:
  let \(w\) be an element of the rational away Tate module `RationalAway G T p`.
  Suppose its \(\ell\)-adic coordinate `tateEval G T p v w` is \(k\) times an
  element of the integral \(\ell\)-adic image at every retained place. Then
  \(w=k\cdot t\) for some \(t\) in `awayIntegralImage G T p`. For \(k\neq0\)
  take \(t=k^{-1}w\) in the \(\mathbb Q\)-vector space `RationalAway G T p`;
  its coordinates are the given integral elements. For \(k=0\) all
  coordinates of \(w\) vanish, so \(w=0\) (`ext_tateEval`).

## Transport and level coordinates

- `Langlands.AbelianScheme.Tate.PrimeAdic.exists_rationalTransport_sub_eq_nsmul`:
  let \(A\) be an abelian scheme over \(S\), \(p\) a prime whose powers are
  units on \(S\), and \(e\) a finite étale path from a geometric point
  \(s\) to a geometric point \(t\). The transports are those of
  `Langlands/AbelianScheme/Tate/PrimeTransport.lean`, defined from a proof
  `htor` of `TorsionFiniteEtaleStatement`. Let \(z\) be an integral \(p\)-adic Tate
  vector at \(s\) and \(z'\) one at \(t\). If the transport of \(z\) and
  \(z'\) have the same level-\(p^N\) coordinate (`evaluation … N`), then the
  rational transport of the rational image of \(z\) minus the rational image
  of \(z'\) is \(p^N\) times an element of the integral image at \(t\). The
  difference of the integral vectors has vanishing level-\(p^N\) coordinate,
  so it is \(p^N\) times an integral vector
  (`exists_smul_eq_of_evaluation_eq_zero`), and rational transport extends
  integral transport (`toRational_transport`).

## Integral Harris tuples

In `HarrisKottwitzPrimeLocalTuple`, \(p\) is prime and \(X\) is an integral
Harris tuple over a scheme \(S\) over `PrimeLocalRingOfIntegers K p`.

- `placePrime_pow_isUnit s v m`: the powers of the prime below a retained
  place are units on \(S\) (`awayIndex_isUnit`).
- `X.primePath v c`: for a finite étale path \(c\) between geometric points
  \(a\) and \(a'\), the transport of the rational \(\ell\)-adic Tate module
  of the tuple's abelian scheme from \(a\) to \(a'\), a
  \(\mathbb Q_\ell\)-linear equivalence (`rationalTransport`).
- `tateEval_awayPath`: the \(\ell\)-adic coordinate of the away transport
  `X.awayPath c z` is `X.primePath v c` applied to the \(\ell\)-adic
  coordinate of \(z\).
- `exists_primePath_sub_eq_nsmul_of_coprime`: if \(k\) is prime to \(\ell\),
  \(y\) is integral at \(a\) and \(y'\) is integral at \(a'\), then
  `X.primePath v c y - y'` is \(k\) times an integral element at \(a'\).
  Transport preserves integral images
  (`rationalTransport_mem_integralImage_iff`), and \(k\) is a unit of
  \(\mathbb Z_\ell\).
- `exists_primePath_sub_eq_nsmul_of_evaluation`: if the transport of an
  integral vector \(z\) at \(a\) and an integral vector \(z'\) at \(a'\) have
  the same level-\(\ell^N\) coordinate, then the transport of the rational
  image of \(z\) minus the rational image of \(z'\) is \(\ell^N m\) times an
  integral element at \(a'\), for every \(m\) prime to \(\ell\).

The remaining results fix the data of `awayFrameOfGeometric`: an actual
polarization \(\mathrm{pol}\) (`hpol`) with `X.polarization = homToHomP p
pol` that is a prime-to-\(\ell\) quasi-isogeny at almost every retained place
(`hiso`), a full lattice `Lat` of \(A\) on which the Hodge PEL form is
integral (`hint`), and \(\ell\)-adic frames `frame a v` at every geometric
point \(a\) and retained place \(v\). For each frame, the preimage of the
integral \(\ell\)-adic image under `(frame a v).1` is the
\(\mathbb Z_\ell\)-span of `Lat` (`integral a v`).

- `awayFrameOfGeometric_congr_of_primePath k c hloc`: suppose that at every
  retained place \(v\) and for every \(y\) in the \(\mathbb Z_\ell\)-span of
  `Lat`, `X.primePath v c ((frame a v).1 y) - (frame a' v).1 y` is \(k\)
  times an integral element at \(a'\). Then for every \(x\) in
  `awayIntegralSource p Lat` the transport of the away frame at \(a\)
  applied to \(x\) minus the away frame at \(a'\) applied to \(x\) is \(k\)
  times an element of the integral away image at \(a'\). This is the
  hypothesis `hcong` of `awayLevelOfGeometric` for the path \(c\). The proof
  computes the \(\ell\)-adic coordinates of the difference
  (`tateEval_awayPath`, `tateEval_awayFrameOfGeometric`). The
  \(\ell\)-adic coordinate of \(x\) lies in the \(\mathbb Z_\ell\)-span of
  `Lat` (`mem_awayIntegralSource`). The result then follows from
  `exists_mem_awayIntegralImage_nsmul_eq`.
- `awayFrameOfGeometric_congr_of_evaluation v₀ N c hev`: the same
  conclusion for \(k=\ell_0^N\), with \(\ell_0=\) `placePrime p v₀`. The
  hypothesis `hev` asks that for every \(y\) in the
  \(\mathbb Z_{\ell_0}\)-span of `Lat` there be integral vectors \(z\) at
  \(a\) and \(z'\) at \(a'\) with rational images `(frame a v₀).1 y` and
  `(frame a' v₀).1 y`, whose level-\(\ell_0^N\) coordinates agree after
  transport along \(c\). At \(v_0\) the local hypothesis of the previous
  result comes from `exists_primePath_sub_eq_nsmul_of_evaluation` with
  \(m=1\). At every other retained place the prime is different from
  \(\ell_0\) (`placePrime_injective`), so it is prime to \(\ell_0^N\). There
  the local hypothesis comes from `exists_primePath_sub_eq_nsmul_of_coprime`,
  because both frame values are integral.

## The away level

`X.awayLevelOfEvaluation hAway compatibility pol hX frame Lat integral hint
hpol hiso U v₀ N hU hev` is an away level structure `X.AwayLevel hAway
compatibility U` (it additionally assumes `[FiniteDimensional ℚ A]`,
`[Nontrivial A]`, `[QuasiSeparatedSpace S]` and `[IsLocallyNoetherian S]`). It
is defined for:

- a tame level \(U\) whose elements are, by `hU`, exactly the tame points
  whose right multiplication preserves `awayIntegralSource p Lat` and is
  congruent to the identity on it modulo \(\ell_0^N\);
- `hev` for every finite étale path \(c\) between geometric points, as
  above.

It is `awayLevelOfGeometric` with \(k=\ell_0^N\), with `hcong` supplied by
`awayFrameOfGeometric_congr_of_evaluation`. By `awayLevelOfEvaluation_orbit`,
its orbit at a geometric point \(a\) is the \(U\)-orbit of the away frame
assembled from the frames at \(a\).

## Origin

In R. Kottwitz, Points on some Shimura varieties over finite fields,
J. Amer. Math. Soc. 5 (1992), §5, pp. 390–391, a prime-to-\(p\) level
structure on an abelian scheme over a connected base is a \(K^p\)-orbit of
similitudes of the rational away Tate module that is fixed by the
fundamental group. The Library formalizes this as `AwayLevel`. This module
is derived content. For \(K^p\) the stabilizer of a lattice that is
congruent to the identity modulo \(\ell_0^N\), it reduces the transport
condition on away frames to a condition on level-\(\ell_0^N\) coordinates of
integral \(\ell_0\)-adic Tate vectors. The module does not construct
\(\ell\)-adic frames or prove `hev` for a given family.
