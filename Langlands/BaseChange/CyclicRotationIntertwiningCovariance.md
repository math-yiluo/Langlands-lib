# Rotation covariance of the rational simple intertwiner

For \(s=(i,i+1)\), let \(R_s(a)\) be the simple operator formula on inverse
Weyl coordinates, with source ratio \(a=z_i/z_{i+1}\) and target parameters
\(z\circ s\). The specialization of Waldspurger's rational operator requires
\(1-qa\ne 0\). The Lean formula uses \(0^{-1}=0\) in \(\mathbb C\), so
`normalizedSimple` is the zero operator when \(1-qa=0\). The basic Iwahori
rotation has coordinate operator \(C_z\) given by
\[
 (C_z x)(w) = b^{2r-m} z_r x(\tau w),
 \qquad r=w^{-1}(m), \qquad b^2=q,
\]
where \(b\ne 0\) and \(\tau\) is the cyclic successor permutation.
`rotationCoordinates_mul_normalizedSimple` proves the operator identity
\[
 C_{z\circ s} R_s(a) = R_s(a) C_z .
\]
At the positive residue square root, `rotationCoordinates_eq_test`
identifies \(C_z\) with the actual integrated normalized rotation test.

The proof expands both operators on the coordinates at \(\tau w\)
and \(\tau ws\). If the diagonal position \(r\) is outside the two
exchanged indices, neither of their images wraps under the cyclic shift.
Their order is preserved and the two rotation coefficients coincide.
If \(r=i\) or \(r=i+1\), exactly one image wraps and the simple formula
switches between ascent and descent. The factors at the two neighboring
positions differ by \(b^2=q\), and \(a z_{i+1}=z_i\) gives the match of
the parameter factors.

Source. J.-L. Waldspurger, *Sur les intégrales orbitales tordues
pour les groupes linéaires: un lemme fondamental*, IV.1, the rotation
(printed p. 862), V.2, localized generators (printed p. 867), and
V.4, intertwining of Hecke modules (printed pp. 868–870).
[Original paper](https://doi.org/10.4153/CJM-1991-049-5)
