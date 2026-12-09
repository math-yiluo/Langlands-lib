# The cosocle formula for juxtaposed genuine cuspidal segments

Module `Langlands.Covering.KazhdanPatterson.KPSegmentLinkedHeadJuxtaposed`.

`KPJuxtaposedSegmentHeadFor` expresses the empty-intersection cosocle
formula for \(L\) in Proposition 7.4 of
Kaplan, Lapid, and Zou (p. 1083). Suppose \(\Delta_1\) is weakly
equivalent to \(\delta_1\), and \(\delta_1\) precedes \(\Delta_2\) with
disjoint support. A segment \(U\) with their union as support has degree
\(\deg\Delta_1+\deg\Delta_2\). At the product's central character,
transported to \(\deg U\), each \(L(U)\) is the irreducible head of
\(L(\Delta_1)\times L(\Delta_2)\).
`KPProductCalculus.isIrreducibleHead_of_precedes_of_inter_eq_empty` proves
this formula from product calculus and uniqueness of the reducibility
exponent.
[Kaplan, Lapid, and Zou](https://doi.org/10.1090/ert/659)

The split theorem `KPProductAssociativityFor.isIrreducibleHead_initialSplit`
uses the irreducible head of the full increasing induction and its
surjection onto the induction of the heads of the two consecutive pieces.
The head descends with its kernel uniqueness. A realization of the
two-factor product is isomorphic to that induction. The theorem
`KPProductAssociativityFor.isIrreducibleHead_of_weaklyEquivalent_split`
transports the split along weak equivalences, carrying the factors,
product, and central character along degree equalities.

The juxtaposed presentation identifies the two pieces and their union up
to equality of support. Those support equalities supply the weak
equivalences for the transported split and give the claimed formula.
