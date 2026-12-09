# The uniform Jacquet module of a pair of segment socles

`KPMultisegmentOrdering.ofPair` records two segment occurrences and their
total degree. Its two-block shape has the segment degrees as block sizes.
`KPMultisegmentOrdering.ofPair_isSocleProduct` identifies the product of the
two given segment socles with the ordered multisegment product.

With `KPProductCalculus` for the fixed covered family, the full-word
formula gives length one for the normalized Jacquet module of a segment
socle on the uniform shape of its base rank. The two-segment count also
assumes `KPMetaplecticTensorJacquetLengthFor`, the multiplicativity of
relative Jacquet lengths for that family. For a supplied normalized
product of two segment socles at a compatible ambient character, with
lengths \(a\) and \(b\) and common positive base rank \(d\), the
normalized Jacquet module on the shape with \(a+b\) blocks of size
\(d\) has length \(\binom{a+b}{a}\). The two-block count gives
`IsKPPairProduct.kpJacquetLength_eq_choose`.

The length-two criterion uses `KPProductCalculus` for the fixed family
and the same product and rank hypotheses. Write \(J\) for normalized
Jacquet on that uniform Levi. For a supplied irreducible socle \(S\)
and irreducible head \(W\) of the product \(P\), the criterion requires
\(J(P)\) to have finite length. It measures properness by
\(\operatorname{length} J(W)<\operatorname{length} J(P)\) and requires
\(\operatorname{length} J(P)\leq
\operatorname{length} J(S)+\operatorname{length} J(W)\).
The product embeds into induction from a quasicuspidal tensor on the
uniform Levi, where \(J\) detects nonzero subquotients. The proof
transports the lengths to the standard root Levi using the normalized
Jacquet comparison isomorphism and uses this detection to show that
\(P\) has length two.

The covered cuspidal induction and segment Jacquet formulas are from
Kaplan–Lapid–Zou, §5.5 and §7.1. Counting the two-block shuffles gives a
numerical form of the Jacquet comparison in Lapid–Mínguez, Appendix A,
Lemma A.9.
