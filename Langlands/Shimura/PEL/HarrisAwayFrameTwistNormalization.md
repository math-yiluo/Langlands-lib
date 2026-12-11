# Twist normalization of away frames by the degree of the polarization

Fix a prime \(p\), a prime-local Harris datum `Dat` at \(p\) with a chosen
reference lattice \(\Lambda\subset A\) (the class `Dat.ReferenceLattice`), and
a prime-local Harris tuple \(X\) over an \(S\)-scheme with a geometric point
\(a\). An away frame \(\eta\) of \(X\) at \(a\) (`AwayFrame`) is an
\(A\otimes\mathbb A^p_f\)-linear isomorphism
\(\mathbb A^p_f\otimes A\cong V^p(X_a)\) carrying the base change of the
Hodge PEL form to the away Weil pairing of the tuple's polarization, up to an
isomorphism of \(\mathbb A^p_f\) with the rational away Tate twist. By
`Langlands/Shimura/PEL/HarrisKottwitzPrimeLocalIntegralFrame.lean`, \(\eta\)
is integral (`AwayFrame.IsIntegral`) when

1. its lattice (`η.lattice`, the image of the away span of \(\Lambda\)) is the
   integral away Tate module \(T^p(X_a)\), and
2. it normalizes the twist with the scalar \(1\) (`η.TwistNormalizes 1`): for
   some isomorphism \(b\) of \(\hat{\mathbb Z}^p\) with the integral away Tate
   twist, the away Weil pairing of the frame values is the base change of the
   Hodge PEL form, read in the rational away twist through \(b\). (For a
   scalar \(r\), `η.TwistNormalizes r` asks that \(r>0\), that \(r\) is a unit
   at \(p\), and that \(r\) times the away Weil pairing has this form.)

The tuple's polarization is only a polarization up to prime-to-\(p\) isogeny
(an element of `HomP p`). This module shows that condition 2 follows from
condition 1 when the tuple's polarization comes from an actual polarization
whose degree is the one prescribed by the datum. In the moduli problem of
Kottwitz (J. Amer. Math. Soc. 5 (1992), §5) the polarization is given only up
to a scalar in \(\mathbb Z_{(p)}^\times\); the mathematical point here is that,
once the lattice is fixed, an actual polarization of the prescribed degree in
that rational ray is unique, so the twist scalar it induces is \(1\).

All results are in the namespace
`Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple.AwayFrame`.

## Declarations

- `selfRealization η hlat : η.LatticeRealization`. Here `hlat` is condition 1:
  a vector \(w\) of the rational away Tate module lies in `η.lattice` exactly
  when it is the image of an integral away Tate vector of \(X\) (`toRational`).
  The realization is the tuple's own abelian scheme with the identity as its
  prime-to-\(p\) isomorphism. (The Library's `integralRealization` builds the
  same realization from the full integrality hypothesis; `selfRealization`
  needs only condition 1.)
- `twistNormalizes_one_of_hasDegreeSquare`. Assume that the base \(S\) is
  locally Noetherian and connected, that condition 1 holds (`hlat`), and that
  the tuple's polarization is the prime-to-\(p\) image `homToHomP p pol` of an
  actual polarization `pol : X.abelian ⟶ X.dualWitness.dual P`
  (`X.dualWitness.IsPolarization P pol`) of degree \(d^2\) with \(d>0\)
  (`HasDegreeSquare pol d`). Assume also that \(d\) is a normalized degree index
  of the datum (`Dat.IsNormalizedDegreeIndex P hAway compatibility d`: every
  normalized polarization of every lattice realization of every away frame of a
  tuple for `Dat` over a connected locally Noetherian base has degree \(d^2\)).
  Then `η.TwistNormalizes 1`.
- `isIntegral_of_hasDegreeSquare`: under the same hypotheses, `η.IsIntegral`.

## Proof

Let \(M\) be `selfRealization η hlat`. Since \(S\) is connected and locally
Noetherian, \(M\) has a normalized polarization \(N\)
(`LatticeRealization.nonempty_normalizedPolarization`): a positive rational
\(r\) (`N.scalar`) that is a unit at \(p\), with `η.TwistNormalizes r`, and an
actual polarization \(\lambda_N\) of \(M\) (`N.hom`) that is a prime-to-\(p\)
isogeny and equals \(r\) times the transported polarization in the
prime-to-\(p\) category. By the degree-index hypothesis, \(\lambda_N\) has
degree \(d^2\).

Transport `pol` along the identity to the dual witness of \(M\)
(`DualWitness.transportMap`); the result \(\lambda\) is still a polarization
(`DualWitness.isPolarization_transportMap`) of degree \(d^2\)
(`hasDegreeSquare_iso_iff`), and its prime-to-\(p\) image is
`M.transportedPolarization` (by `compP_homToHomP` and
`DualWitness.dualP_homToHomP`). Hence \(\lambda_N = r\lambda\) in the
rationalized category (apply `homPToHom0` to `N.hom_localizes`, using
`N.localScalar_eq`). Two rationally proportional polarizations of the same
degree \(d^2\) of a positive-dimensional abelian scheme coincide
(`DualWitness.eq_of_rational_multiple_of_hasDegreeSquare`, applied with
relative dimension \(g=[E:\mathbb Q]\,n^2>0\)), so \(\lambda_N=\lambda\).

Then \((r-1)\lambda = 0\) in the rationalized category. If \(r\ne 1\), the
rational class of \(\lambda\) vanishes, so \(m\lambda = 0\) for some nonzero
integer \(m\) (`Rationalization.ofHom_eq_iff_exists_zsmul_eq`). Applied to
\(m\lambda = 0\cdot\lambda\), positivity of the ratio of proportional
polarizations (`polarizationRayPositivity`) gives \(m\cdot 0>0\), which is
false. So \(r=1\), and `N.normalizes` is `η.TwistNormalizes 1`.
`isIntegral_of_hasDegreeSquare` pairs this with `hlat`.
