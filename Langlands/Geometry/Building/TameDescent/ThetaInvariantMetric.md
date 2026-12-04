# A complete building metric invariant under a chart action

`MaximalUnramified.thetaInvariantMetric` classically chooses a complete
nonpositively curved metric on the supplied reduced building over the
maximal unramified field. Its return type certifies that the chart
action and the existing rational-point action are isometric.

The retraction metric witnesses existence. By the metric construction
of Kaletha–Prasad §4.2, it is complete and nonpositively curved, restricts
to the Euclidean root distance on the base apartment, and is invariant
under rational points. `IsThetaBuildingAction.isometry` uses common
apartments and the permutation of the root forms under each chart
isomorphism to obtain invariance under the chart action.

`exists_thetaFixedPoint_of_finite_invariant` applies the stabilizer
fixed-point theorem to a nonempty finite invariant set. The resulting
point is fixed by the chart action and by every rational group element
that preserves the set. This uses Kaletha–Prasad, *Bruhat–Tits Theory:
A New Approach* (2023), Theorem 1.1.15(2), printed p. 6 (PDF p. 37),
with the corrected geodesic hypotheses.

- Source `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
  `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
- Source `kaletha-prasad-2024-corrections`, §1.1, PDF pp. 1–2, SHA-256
  `23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`.
