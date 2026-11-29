# Exterior powers of a product of modules

For modules \(M\) and \(N\) over a commutative ring \(R\), the \(n\)-th
exterior power of \(M\times N\) is the sum of
\(\bigwedge^p M\otimes_R\bigwedge^q N\) over \(p+q=n\).
The map on each summand applies the exterior-power maps induced by
\(m\mapsto(m,0)\) and \(n\mapsto(0,n)\), then wedges the images in
the order \(M,N\).

The proof uses Mathlib’s exterior algebra equivalence with the graded
tensor product of the two exterior algebras. Its inverse sends a
homogeneous pure tensor to the stated wedge product. The tensor product
of the two graded direct sums is a direct sum over pairs of degrees.
Group those pairs by total degree. On the resulting direct sums the
inverse acts componentwise, so its bijectivity gives bijectivity in each
degree.
