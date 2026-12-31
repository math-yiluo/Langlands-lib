# Source data for the rational flag diagram

For the two paths in AGIKMS, §6.5, Theorem 6.5.1 (p. 114), we pull the flags back along partial products of the representatives. `Series.atLift` keeps the source representation and the complete family of twists. The target Iwasawa decomposition gives one for the pullback and continuity of the projection is preserved by conjugation. The compact chart gives a flat extension of each section.

There are at most six flags in `visited`. By applying these facts to the initial series and five partial products, `visited_picture` proves Iwasawa and flat extension for every member. `sourceComparison` obtains the reordering comparison through the marked exponent. `sourceProducts` gives the four product witnesses off an analytic exceptional set on imaginary parameters. Both use the same source operators and scalar factors.

These conclusions require the ambient source laws for the chosen normalized values, inclusion of the visited flags, and the meromorphic and scalar data of `SourceQuotients`. For the four products the integral comparisons, compact membership of the lift and an entire horizontal factor are additional hypotheses.
