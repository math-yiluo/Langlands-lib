# Exactness on Picard torsion from the vertical divisor sequence

`NumericalType.exists_zsmul_of_degreeMatrix_mulVec_eq_zero` describes the kernel
of the degree matrix when there is a component of multiplicity one. If \(v\)
lies in this kernel, multiplying the rows by the constant-field degrees puts
it in the kernel of the intersection matrix. At an index \(i\) maximizing
\(r_i=v_i/m_i\), the difference of the two kernel equations gives
\(\sum_j a_{ij}m_j(r_i-r_j)=0\), with nonnegative terms. Thus \(r_i=r_j\)
for every adjacent \(j\), and connectedness gives equality across the graph.
The coordinate of multiplicity one makes the common ratio integral.

`picardTorsionSequence_of_verticalDivisors` applies this result to a vertical
divisor sequence with its multidegree formula. The degree map to the numerical
Picard group descends through generic restriction since the multidegree of a
vertical divisor is in the image of the degree matrix. A class with zero
generic restriction and zero multidegree is a multiple of the entire special
fibre, so it is zero by the principal-fibre relation. The multidegree of a
torsion class is zero. Finally, a torsion class on the generic fibre with
numerical degree zero has a lift of degree zero after subtracting a vertical
class. The given torsion exponent kills this lift because it kills both its
generic restriction and its multidegree.

This is the algebra in the Stacks Project, *Semistable Reduction*, Lemmas
13.1–13.3, using the vertical divisor sequence of Lemma 9.5.
