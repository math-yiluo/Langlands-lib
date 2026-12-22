# Clearing entire denominators in linear equations

Consider a complex vector space of families \(\prod_{z\in Z} V_z\) over a
complex normed space \(Z\). No topology is needed on the fibers. For a
subspace \(S\) closed under multiplication by entire scalar functions,
`entireSaturation` consists of the families \(x\) with \(d x\in S\) for
some entire scalar function \(d\) that is not identically zero. For example,
the fibers can be spaces of linear maps and a single \(d\) then clears every
input of a map.

The main result `EntireStable.mem_saturation_of_difference` concerns
commuting endomorphisms \(A,B\) preserving \(S\) and commuting with
pointwise scalar multiplication. Suppose \(p(A)x=q(B)x=0\) for monic
complex polynomials \(p,q\). If
\[
  (A-B)x-fx
\]
belongs to the saturation for a nonconstant entire function \(f\), then
\(x\) belongs to it too. This gives an induction step for triangular
equations in which lower terms have already been expressed using known
families and scalar denominators.

Here is the algebraic argument behind the result. Work modulo an invariant
subspace and suppose the class of \(x\) is nonzero. Factor \(p\) into
linear factors over the complex numbers. Apply these factors in \(A\)
until the next one would kill the class. This produces a nonzero
eigenvector modulo the subspace. Commutation preserves both the difference
equation and the relation for \(q(B)\). Repeat with \(q\) in \(B\), now
preserving the first eigenvalue as well. The resulting common eigenvector
forces multiplication by \(f\) to have the difference of the two
eigenvalues as an eigenvalue. `mem_of_algebraic_difference` implements
this argument using representatives throughout.

For the saturation such an eigenvector is impossible. If \((f-c)y\)
belongs to it, multiply its denominator by \(f-c\) to obtain one for \(y\).
Products of nonzero entire functions remain nonzero by
`SeveralComplex.eq_zero_of_mul_eq_zero`. The same observation gives the
common denominator for addition, and commutation passes invariance of
the original subspace to its saturation.
