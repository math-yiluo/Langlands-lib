# The generic member's pairing from principal comparisons

`TablePairingStatement` is a pointwise sufficient condition for the
nonarchimedean conclusion of AGIKMS, arXiv:2410.13504v3, Corollary D.1.3
(pp. 180–181). It combines the principal comparison with the component
calculation in Appendix D.3 (p. 183). The factor comparisons only have to
determine total Whittaker multiplicity. This gives a route which does not
use induction on packet cardinalities.

Fix a finite extension of a $p$-adic field in the `PadicField` model, a
classification table $B$ with transfers $D$, and a realization $X$ of
connected packets over a set $M$ of keys. Fix $x\in M$ with tempered
parameter and one actual Whittaker datum on its connected group. Assume
`D.ECR1` at $x$ and `PrincipalCalibration` there for that datum. The
principal input allows a trivial group with singleton packet or the
twisted general linear comparison with its specified spectral, orbital,
transfer and normalization data.

For every connected sign with nonzero class in the full component
quotient, take the **chosen** ordered split for that sign. Require both
factor keys to belong to $M$. At each of them assume `D.ECR1` and
`PrincipalCalibration` for every Whittaker datum. Also require

* `ProductECR` for this source packet at the given datum and sign, on
  matching product tests including finite sums of pure tensors, and
* for every realization of the external tensor products, three table
  charts at the given source datum and the two factor base data, with
  `SplitCalibration` for every coordinate system they realize. This
  includes the regular orbit, lattice, sign and transfer conditions
  and the two factor symmetries described in `CalibratedSplit`.

Then the source has `UnitMultiplicity` and satisfies `GenericAt` for the
specified datum. In particular exactly one member has a nonzero Whittaker
functional, its functionals are proportional, and the value of its
component character is one everywhere. No packet size hypothesis is
needed since the source principal comparison gives existence and
uniqueness even in the singleton case.

The product distribution identity is an explicit hypothesis as in
`TableInduction`. Matching of individual pure tensors alone would not
supply matching preimages for the summands. This result uses a character
identity at the source rank. It cannot be invoked to establish that same
identity in an induction such as Appendix D.2. The construction of the
calibrations and the verification of these identities for particular
classical groups are separate mathematical inputs.
