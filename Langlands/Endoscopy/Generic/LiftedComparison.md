# Connected comparison with matching before averaging

`Langlands.Endoscopy.Generic.LiftedComparisonStatement` gives a sufficient
condition for `ClassicalPacket.Comparison` at a fixed split. It combines the
regular coefficient comparison of AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, Appendix D.3, pp. 183–185, with
the character averaging of Remark 1.6.2 (3), pp. 22–23.

Use coordinates on the three connected groups. In each group assume the
normalized trace on the lift of any test $f$ reads the connected characters
on its outer average. This is the trace condition obtained in
[`LiftedTrace`](LiftedTrace.md) for the indicated packet charts.

Take three germ models and a tensor expansion on the factors. The regular
tests use the source orbit for the chosen Whittaker datum and all pairs of
factor orbits with their respective Whittaker data. Assume the source
orbital realization, the three `AtOrbit` hypotheses, invariant fibres on
the factors, and symmetries of all three models. Require the Kottwitz
identity for the Weil data and the specified normalized value at the
distinguished orbit. On the given sequence tending to zero, require
transfer for all scaled charts with the given Lie matching relation.
Its group matching equation is the original transfer equation on the
lift of the source test and the extension by zero of the product test.

These hypotheses imply existence of a comparison with the indicated
orbit and lower germ universes. No compatibility of the matching equation
with outer averaging is assumed.
