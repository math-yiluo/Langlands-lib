# The twisted derivative on a prescribed interior model

This specializes the one-step derivative of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix C.2–C.3, to a segment quotient and an irreducible supercuspidal test $\tau$ of positive degree. Both measures in the twisted comparison are Haar measures.

* `SegmentModel.twisted_ne_zero_iff` shows that the derivative is nonzero exactly when $\tau$ realizes the last member and its conjugate dual realizes the first member of the segment. This criterion needs no choice of an interior model.
* Given a realization $C$ of the open interior and a match of both endpoints, `SegmentModel.interiorExtension` gives an involution on $C$. For a prescribed extension $W$ on $C$, `twisted_eq_iff` characterizes equality of the derivative with the twisted character of $W$ by the endpoint match and equality with that involution.

To compare interior models, `equiv_of_seg_eq` upgrades one segment quotient to a strong head by the segment constituent existence theorem. Rewriting the other quotient using the same supercuspidal representative then gives an equivalence. Two nonempty interiors have the same length and base, so this applies. For a length-two segment the two models reduce to the specified trivial line. The resulting equality of simple classes transfers the ordinary derivative formula to any given $C$.

The nonvanishing proof combines the ordinary formula in the matching case with nonvanishing of the twisted character of a simple derivative. In the other case ordinary vanishing already gives twisted vanishing. A prescribed extension has nonzero twisted character, so equality with its character forces a match. The trace criterion for the unique extension on a simple derivative now gives the operator equality in both directions. This does not compute a Whittaker normalization.
