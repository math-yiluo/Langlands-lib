# Socle of the forward product of two segment heads

Let \(A\) precede \(B\). The theorem `KPCuspidalSegment.Precedes.memberWeakClass_ne_last`
shows that the last member of \(B\) has a weak cuspidal class distinct from the classes
of all members of \(A\). The proof presents the two segments as intervals on a common
cuspidal line. Their right endpoints are strictly ordered. Equality of supports
preserves lengths and weak classes at each offset, so the endpoint comparison gives
the result for the original presentations.

`KPForwardSegmentHeadSocleFor` expresses existence of an irreducible genuine socle in
every normalized product \(L(A)\times L(B)\) in precedence order. The theorem
`kpForwardSegmentHeadSocle` proves it for the Hilbert-pairing Kazhdan–Patterson family
under uniqueness of the reducibility exponent and the tensor factor and Jacquet
support criteria in its hypotheses. Every weak support of \(L(A)\) consists of
the member classes of \(A\), while every Jacquet head of \(L(B)\) contains the last
class of \(B\). Thus the support criterion gives Jacquet multiplicity one, which implies
the socle assertion by first adjunction. This is a step toward the segment-head product
formulas of Kaplan, Lapid and Zou, Proposition 7.4.
