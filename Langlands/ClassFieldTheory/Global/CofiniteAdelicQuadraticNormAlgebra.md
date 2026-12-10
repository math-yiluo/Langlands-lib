# Finite adelic quadratic norm lifts in finite commutative algebras

Let \(A\) be a finite commutative algebra over a number field \(F\) and
let \(d,a\in A^\times\). `cofiniteAdelicQuadraticNormAlgebraLift` chooses
one pair \(x,y\) in \(\mathbb A_{F,f}\otimes_F A\) whose evaluation
satisfies \(x_v^2-dy_v^2=a\) in \(F_v\otimes_F A\) at almost every
finite place \(v\).

The Artinian quotient \(A_{\mathrm{red}}\) is a finite product of number
fields. For each field factor, the construction
`exists_cofinite_adelicQuadraticNorm_of_field` provides the coordinates.
The tensor product commutes with the finite product, and evaluation
preserves these coordinate maps. This gives the equation almost
everywhere in the reduction.

The quotient map admits a section since \(A_{\mathrm{red}}\) is formally
smooth and the nilradical is nilpotent. The images \(d_0,a_0\) under this
section of the reductions of \(d,a\) satisfy \(d_0/d=1+n_d\) and
\(a/a_0=1+n_a\) with both \(n_d,n_a\) nilpotent. Take square roots \(t,r\)
of these factors via `exists_square_one_add_of_nilpotent`. If the section
gives coordinates \(X,Y\), the corrected coordinates \(rX,rtY\) satisfy
the desired norm equation.
