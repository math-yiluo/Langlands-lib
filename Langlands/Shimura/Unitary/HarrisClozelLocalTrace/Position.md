# Relative position and Cartan energy

For an integral vector \(a\) let \(H(a)=\sum_{i,j}(a_i-a_j)^2\). The
height of a matrix is the energy of its decreasing Cartan vector. Scalar
shifts and permutations preserve energy. For \(c_s(i)=1_{b_i\ge s}\), sum
the energy increments \(H(a+c_s)-H(a)\) over the thresholds above a lower
bound and up to an upper bound of \(b\). Counting the thresholds separating
each pair gives
\[
 H(a+b)-H(a)-\sum_{i,j}\big((b_i-b_j)^2-|b_i-b_j|\big).
\]
All the subtracted terms are nonnegative. Thus if no threshold lowers energy,
`energy_gap_bound` bounds each such term by the full energy increase.

`relative_position` relates this calculation to two matrices \(x,y\). Take
\(b=-\operatorname{coord}(y^{-1}x)\). The Cartan decomposition and upper
Bruhat decomposition over the residue field give integral \(k,l\) with
\(y=xkt_bl\), and a permutation \(a\) of the Cartan vector of \(x\).
Here \(t_b=\operatorname{diag}(\pi^{b_i})\). The upper triangular lifts
are absorbed into integral factors. The remaining matrix is congruent to
the identity modulo the maximal ideal. Hence conjugating it by a threshold
diagonal preserves integrality in both directions. The height of
\(xkt_{c_s}\) is exactly \(H(a+c_s)\).

For the full step, every principal minor of that remaining matrix is a
unit. Applying the Cartan minor bounds gives tail-sum inequalities and the
determinant gives equality of total sums. Sorting and summation by parts
then give \(H(a+b)\le\operatorname{height}(y)\). This one-sided inequality
is enough for the displacement bound.

## Origin

This is an internal step of the [local trace proof](../HarrisClozelLocalTraceProof.md).
The application is the regular-set nonvanishing used in L. Clozel, *Représentations
galoisiennes associées aux représentations automorphes autoduales de GL(n)*,
Publ. Math. IHÉS 73 (1991), proof of Proposition 4.11, printed pp. 129–130
after (4.21). The auxiliary argument here is derived directly for that application.
