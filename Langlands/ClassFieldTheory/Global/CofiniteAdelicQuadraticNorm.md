# Finite adelic solutions to quadratic norm equations

For a number field \(K\), a nonzero \(d\in K\), and \(a\in K^\times\),
`cofiniteAdelicQuadraticNormLift` gives two finite adeles \(x,y\) of \(K\)
such that \(x_q^2-dy_q^2=a\) for almost every finite place \(q\) of \(K\).
When \(d=r^2\), the diagonal coordinates \((a+1)/2\) and \((a-1)/(2r)\)
give the identity. Otherwise, apply the cofinite adelic determinant norm
lift for the quadratic extension. The base-change equivalence for the
quadratic algebra identifies its determinant norm with \(x^2-dy^2\).

For a number field extension \(K/F\),
`exists_cofinite_adelicQuadraticNorm_of_field` transports the solution to
\(\mathbb A_{F,f}\otimes_F K\) using the finite adele tensor equivalence.
The finite exceptional set of places of \(K\) projects to a finite set of
places of \(F\). Outside that set the equation holds in every completed
tensor factor over the base place. The two tensor coordinates are fixed
finite adelic tensors, with their evaluations giving these local solutions.
