# Kottwitz's pseudo-stabilization of Harris automorphic traces

`harrisKottwitzPseudoStabilization` proves
`HarrisKottwitzPseudoStabilizationStatement`. For the fixed irreducible
admissible finite part, the two real tests give equal sums of traces
weighted by automorphic multiplicity over the given family of real
representations.

The proof applies `harrisKottwitzPseudoStabilization_fromCovolumes` to
the original unitary datum, signature charts and coefficient. It supplies
both volume comparisons used to match the coefficients of rational
conjugacy classes on the geometric side.

* `Langlands.Global.unitarySimilitudeInnerTwistCovolume` identifies the
  covolumes for a unitary similitude group and its hermitian twist with
  compatible trace normalizations.
* `Langlands.Global.similitudeCongruenceVolumeOrderIndependence` makes
  the trace-normalized squared finite congruence volume independent of
  the order at sufficiently divisible levels.

The reduction implements the comparison in the proof of Lemma 4.2 of
Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties* (1992, p. 661). Central averaging preserves the
traces at the specified character. The geometric comparison keeps the
finite conjugacy class fixed and stabilizes at the real place, where
the centralizer sign is constant on the classes being compared. The
same finite Hecke function isolates the prescribed finite part on
both sides of the trace comparison. Grouping the remaining terms by
infinitesimal equivalence gives the two sums in the statement.
