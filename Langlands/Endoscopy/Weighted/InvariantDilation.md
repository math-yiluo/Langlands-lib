# Dilation of invariant points and elliptic monodromy

For homogeneous generators \(T_i\) of degrees \(d_i\), `dilatePoint`
sends a point \(b\) of the invariant quotient to the point whose value
on \(T_i\) is \(c^{d_i} b(T_i)\). For nonzero \(c\), dilation by \(c^{-1}\)
is a left inverse, as one sees on each generator.

For a Levi quotient chart \(C\) and a toral lift \(Y\), `point_smul` proves
that the point of \(cY\) is the dilation of the point of \(Y\). To see this,
write the generator polynomials in a basis of the weight lattice. The
linear evaluation rule for `C.lift` identifies the values of the variables
with the coordinates of \(Y\) in this chart. Scaling these inputs by \(c\)
multiplies the evaluation of the homogeneous polynomial \(T_i\) by
\(c^{d_i}\), by `LinearSystem.eval₂_mul_of_isHomogeneous`.

`EllipticMonodromy.dilate` shows that if \(c\) is nonzero and fixed by
\(\operatorname{Gal}(L/F)\), dilation preserves the elliptic monodromy
condition of `AuxiliaryMonodromy`. An existing lift gives one of the
dilated point by scaling. Conversely every lift \(Z\) of the dilated
point gives a lift \(c^{-1}Z\) of the original point. Its regularity
implies regularity of \(Z\). In its Weyl twist equation the Galois
automorphism fixes \(c^{-1}\), so cancelling this factor gives the
same elliptic twist for \(Z\).
