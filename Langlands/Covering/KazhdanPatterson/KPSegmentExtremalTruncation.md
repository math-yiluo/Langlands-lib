# Weak unlinking after shortening a shortest segment at a common endpoint

Two cuspidal segments are weakly linked exactly when the weak classes on
their cuspidal lines can be identified by an integer shift and the two
intervals in those coordinates overlap or are adjacent, with neither
contained in the other. `IsWeaklyLinkedAtOffset` records the shift and
the interval inequalities. The forward implication uses weak precedence
in one of its two orientations. The shift comes from comparing
presentations on the same line and extending equality of the initial weak
classes along that line. For the reverse implication, the interval on
the other segment's line with the given initial class and length is
weakly equivalent to the original segment. The interval inequalities
make these presentations linked.

Suppose \(\Delta\) and \(\Gamma\) are weakly unlinked. Removing the first
member of \(\Delta\), if a nonempty interval remains, preserves weak
unlinking whenever \(\Delta\) is no longer than \(\Gamma\) in the case
where they share an initial weak class. Indeed, any weak linkage of the
shortened interval would align it with \(\Gamma\) and would also make the
original intervals overlap or be adjacent. The original intervals
therefore satisfy a containment. Containment of \(\Delta\) in \(\Gamma\)
persists after shortening. Containment of \(\Gamma\) in \(\Delta\) can
fail only when they share the initial class. In that case the length
inequality forces equality of the aligned intervals, so the shortened
interval is contained in \(\Gamma\). The proof for removal of the final
member uses the same argument with the final class.

Kaplan, Lapid, and Zou define weak linkage in §7.1, p. 1083, in the
paragraph before Proposition 7.4. Definition 7.3, p. 1082, gives weak
equivalence. The shortening lemmas are interval arguments for the
unlinked-product reduction used in the proof of Theorem 7.5. The
comparison in weak coordinates uses uniqueness of the positive
reducibility exponent.
