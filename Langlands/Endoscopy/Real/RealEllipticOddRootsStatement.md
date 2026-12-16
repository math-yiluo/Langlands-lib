# Adjoint weights of the twisted sign centralizer

This is a coordinate calculation for the dual group in the real twisted
orthogonal setting of [AGIKMS, Appendix E.1](https://arxiv.org/abs/2410.13504v3).
It connects the orthogonal half of `EllipticLattice` to the two odd
spaces in `EllipticInvolution`. The formulas follow from the identification
of a bivector with a skew endomorphism using a symmetric bilinear form.

## The operators

On the space of hyperbolic pairs write \(B\) for `cross` and \(s\) for
`EllipticInvolution.twist r`. The submodule `skewCentralizer r` consists of
endomorphisms \(X\) satisfying
\[
 B(x,Xy)+B(y,Xx)=0,\qquad sX=Xs.
\]
Write \(D(u,v)x=B(v,x)u-B(u,x)v\). The module proves skewness by
symmetry of \(B\). An isometry carries \(D(u,v)\) to \(D(gu,gv)\) by
conjugation. For two eigenvectors the resulting scalar is the product of
the two eigenvalues.

Write \(e_i,f_i\) for the first and second axes on an ordinary plane,
\(c\) for the final sign and \(r_i\) for the sign of plane \(i\).
The final vector \(z_i=(1,cr_i)\) on the last plane is an eigenvector of
\(s\) of sign \(r_i\). The torus `ordinary a` multiplies \(e_i,f_i\) by
\(a_i,a_i^{-1}\) and fixes \(z_i\). The operators `generator` are
\(D(u,v)\) with the following ordered pairs of arguments.

| Index | Pair | Weight |
| --- | --- | --- |
| Toral | \(e_i,f_i\) | \(0\) |
| Lower difference | \(e_j,f_i\) | \(\epsilon_j-\epsilon_i\) |
| Lower sum | \(f_i,f_j\) | \(-\epsilon_i-\epsilon_j\) |
| Lower axial | \(f_i,z_i\) | \(-\epsilon_i\) |

For long roots \(i<j\) and \(r_i=r_j\). The opposite roots interchange
\(e\) and \(f\) throughout, preserving the order of the arguments.
Thus both arguments have the same sign. The module proves commutation
with \(s\), computes the toral operators as the diagonal entries \(1,-1\)
supported on plane \(i\), and proves the conjugation identity
`eigenvector` with weight `vector 1` for each signed root.

## Basis statement

`RealEllipticOddRootsStatement` asserts that the indicated family is a
basis over \(\mathbb C\) of `skewCentralizer r`. The module proves the
count \(p(2p+1)+q(2q+1)\) for blocks of ordinary ranks \(p,q\), including
empty blocks. It states the basis assertion without proving independence
or spanning. The calculation concerns the infinitesimal centralizer and
does not identify an algebraic group or supply a pinning.
