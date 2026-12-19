# Connected comparison for a split classical parameter

`ClassicalComparisonStatement` relates the connected regular character
test in AGIKMS, §D.3 (pp. 183–188), to the use of two classical factors
in Corollary D.1.3 (pp. 180–181). It combines the zero extension and
averaging in Remark 1.6.2(3) (pp. 22–23) with the tensor tests for the
chosen embedding of §1.6 (pp. 21–22).

For any two `ClassicalPacket` objects the external tensor products of
their members are admissible and irreducible. The second assertion fixes
a packet \(X\), a datum \(w\) and a split \(D\) with its two packets
\(X_+,X_-\). For each of the three packets, `Coordinates` identifies the
group with the points of the identity component, lifts its tests by
zero extension and gives an involution \(c\). Write
\(P_cf=(f+f\circ c^{-1})/2\). The fiber trace formula `Reads` is required
on \(P_cf\) for every \(f\). One can use the identity involution when
all tests are allowed.

On the product, `productAverage` applies the two averages independently.
`productTest` extends a function to the full product by zero off the
product of identity components. `averagedMatching` applies the specified
transfer relation to the extended averages on both sides.

Assume a `RegularTest` for this matching, with the indicated Whittaker
data on the factors and a topological field identification. Assume each
of the three actions is compatible with its chart, Fourier transform and
regular distributions in the sense of `OuterCompatible`. Then a
`ClassicalPacket.Comparison` exists. In particular, matching can be
realized with a finite sum of tensor tests whose connected characters
are computed by one and the same expansion for all packet members.
This statement does not assume ECR2 and gives no character identity
between the two sides of the transfer.
