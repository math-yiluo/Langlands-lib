# The two-segment product formulas for segment socles

`KPTwoSegmentSocleProductFormulasFor` states the \(Z\) formulas of
Kaplan–Lapid–Zou, Proposition 7.4, for a fixed family of covers. It
includes length two for weakly linked segments, irreducibility otherwise,
and the socle formula in weak precedence order for both overlapping and
disjoint segments.

For the Hilbert-pairing family, `kpTwoSegmentSocleProductFormulas` uses
`kpSegmentSingletonBase` and `kpMetaplecticTensorJacquetLength` to
discharge the singleton commutation and Jacquet length inputs. The
nested-segment induction and the distinct-rank commutation theorem give
irreducibility in the absence of weak linkage. The
socle formula uses the two forward-order socle theorems and the
degree identities for intersection and union. The linked length
follows from the uniform Jacquet count and the reverse-order theorem,
using contragredience for the forward order.

The segment, product and character conventions are those of
Kaplan–Lapid–Zou, §7.1. The proof uses the peeling arguments in
Lapid–Mínguez, Appendix A, Lemmas A.7 and A.9.
