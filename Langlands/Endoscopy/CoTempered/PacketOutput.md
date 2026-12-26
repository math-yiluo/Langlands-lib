# The normalized vertical and the scalar detected by a marked summand

`PacketSeries.MarkedInput.output` exposes the operators of AGIKMS,
Theorem 6.5.1, p. 114, in the coordinates used by Corollary 6.5.2.
It takes the marked input, the packet hypotheses, the identification
of the paired operator, normalization and residual multiplicity one.
The construction depends on the analytic and geometric data of that
input, including the normalized upper series and its two factorizations.

For the resulting binary identification, write \(V\) for the vertical
map from the sorted induction to the maximal induction, \(T\) for the
top map and \(P\) for the paired map. `vertical` identifies \(V\) in the
compact coordinates with the specified reordering followed by the
quotient in the left column. The equality `long` follows by composing
with the inclusion and applying the factorization of the normalized
long operator. Thus both equalities use the given operators at the
exponent vector for zero.

`selected` identifies the image on the chosen summand with the image
of the specified ambient irreducible and computes the restricted top
map. Irreducibility gives a nonzero vector, whose image under the
embedding is nonzero. Lift it using the range equality. The restricted
top scalar is one or a character value, so the resulting vector still
has nonzero image under \(VT\). This proves `detects`. Evaluation there
proves `Output.unique` even for a competing scalar tested only on that
summand.

`packetDiagram` gives the maximal bijection and a single nonzero value
\(c\) of the continued gamma quotient. `extension`, `square`, `image`
and `inverse` retain this same value. In particular \(PV=cVT\), and
on the included long image the continued dotted arrow is tested by
all linear functionals against \(c^{-1}\) times the included maximal
operator. There is no claim of regularity on the whole dotted domain.

`Output.value` uses uniqueness of extension when the arithmetic equation
is supplied. `Output.test` gives `StarTest` for exactly the marked maps
and the same scalar. Neither step evaluates the local factors independently.
