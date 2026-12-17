# Testing denominators along the root hyperplanes

The inverse comparison over the complement of the discriminant has
coordinates with denominators that are powers of that discriminant. The
following elementary divisibility criteria reduce extension to one flat
algebra per root, even when the test algebra has zero divisors.

Let \(S\) be the toral algebra, \(R=S^W\) and \(D=\prod_i \ell_i\) the
discriminant, where \(\ell_i\) is the linear form of root \(i\).
Suppose \(C_i\) is flat over \(S\) and detects divisibility by \(\ell_i\)
in \(S\). `detect_atPrime` supplies this condition for a faithfully flat
algebra over \(S_{(\ell_i)}\) when \((\ell_i)\) is prime. Indeed, elements
outside the prime become units, whereas \(\ell_i\) remains a nonunit by
faithful flatness.

`product_dvd` detects divisibility by \(D^n\) in \(S\) using the whole
family. Detect the first factor in its corresponding algebra and divide it
out in \(S\). Every nonzero factor acts injectively on every \(C_j\) by
flatness, so cancellation leaves the local divisibilities needed for the
remaining product. Induction handles repeated and associated factors.
`discriminant_dvd` descends the result to \(R\), since cancellation of
\(D^n\) shows that the quotient of invariant elements is invariant.

Finally `flat_dvd` works for a finite family detecting divisibility by any
\(d\in R\). The sequence
\[
R\xrightarrow{d}R\longrightarrow\prod_i C_i/dC_i
\]
is exact at the middle term by the detection hypothesis. Tensoring with a
flat \(R\)-algebra \(A\) preserves this exactness and commutes with the
finite product. If the image of \(a\in A\) is divisible by \(d\) in each
\(C_i\otimes_R A\), each component after reduction is zero. Exactness
therefore gives \(a\in dA\).
