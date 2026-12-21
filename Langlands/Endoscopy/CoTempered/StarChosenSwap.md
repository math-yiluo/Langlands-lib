# Simultaneous Jacquet comparisons for the two Aubert rows

This is a comparison for the uses of AGIKMS, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§§7.1–7.5. The two Aubert rows are the row for the one-factor presentation
and the row for its residual parameter. The ambient comparison is needed
when the inserted block has good parity.

`StarChosenSwapStatement` assumes the weight labeling, exchange, swap and
trace comparison lemmas. For a fixed scalar case and Jacquet table, it
uses the assigned rows with their trace and component comparisons, the
tempered labels on both originals, and bases that read the normalized
traces and agree on retained blocks. It requires an embedding into the
infinitesimal classes and, at good parity, injectivity of the ambient
tempered pairing.

It supplies a Jacquet comparison on the specified inducing row whose
tempered occurrence has the prescribed dual model. With that very
comparison, at good parity there is an ambient comparison on the
specified ambient row. Thus the two comparisons can use one labeling
even if the inserted Weil class was absent from the residual parameter.
