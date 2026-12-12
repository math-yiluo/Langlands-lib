# Conjugacy lifting for integral matrices of invertible order

If two invertible matrices \(s,t\) over a commutative local ring have the same
residue matrix and both satisfy \(s^m=t^m=1\) for a unit \(m\),
`exists_intertwiner_of_reduction_eq` constructs an integral invertible matrix
\(y\) with \(ty=ys\). The matrix `torsionAveragingMatrix s t m` sums
\(t^i s^{-i}\) over \(0\le i<m\). Left
multiplication by \(t\) and right multiplication by \(s^{-1}\) shift the sum by
one term, with equal endpoints. Each summand reduces to the identity, so the
sum reduces to \(m\) times the identity. Its determinant is therefore a unit in
the local ring.

For matrices over a local subring of a field,
`exists_integral_intertwiner_of_reduction_intertwiner` lifts a given residue
conjugator. It first lifts that matrix using `GeneralLinear.IntegralReduction`.
Conjugating by this first lift reduces the problem to equal residue matrices,
where the averaging argument applies.

These lemmas give the conjugacy lifting step of Lemma 3 in Kazhdan's proof of
Lemma 3.2, which invokes Hensel's lemma to pass from residue conjugacy to integral
conjugacy. The finite sum above supplies this step for matrices of order
prime to the residue characteristic.

Reference. D. Kazhdan, *On lifting*, in *Lie Group Representations II*, Lecture
Notes in Mathematics 1041, Springer, 1984, pp. 226–227.
