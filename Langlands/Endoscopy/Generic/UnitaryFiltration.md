# The ordinary unitary Whittaker test

This specializes the ordinary filtration calculation for the generic packet
argument in AGIKMS, Appendix D.1 and D.3. The group is the quasi-split
unitary group in the signed antidiagonal model of Appendix A.3. The
normalization includes the half-trace form used in Appendix D.5.

Let \(E/F\) be the quadratic extension defined by a nonsquare \(a\), with
\(F\) a nonarchimedean local field of characteristic zero. In size \(n+1\)
let \(U\) be the intersection of the unitary group with the upper
unitriangular group. For a unitary additive character \(\psi\) of \(F\)
and \(c\in F^\times\), `unitaryWhittaker` restricts the standard ambient
character to \(U\). Its value on \(u\) is
\[
 \psi\left(\frac{c}{2}\operatorname{Tr}_{E/F}
       \left(\sum_{j=0}^{n-1}u_{j,j+1}\right)\right).
\]
This uses the same scalar as the pairing \(\beta=c\,\mathrm{lieTrace}\).

`UnitaryFiltrationStatement` assumes the module topology on the Lie algebra
and an exponential chart \(e\) sending zero to the identity. It gives
closedness of \(U\), local constancy of the character and symmetry and
nondegeneracy of the pairing. The opposite shift \(x\) lies in the Lie
algebra, is nilpotent and has \(x^n\ne 0\). With \(d=[x,-]\), there are a
compact open additive subgroup \(L\) and a nonzero scalar \(s\) with
\(s^k\to0\) such that
\[
 d^{-1}(z B)=z L+\ker d\qquad(z\in F^\times),
 \quad B=L^\perp
\]
where annihilation uses \(\psi\circ\beta\).

For the indicated local compactness, total disconnectedness and measure
data, suppose the group and Lie algebra Haar measures agree on all
sufficiently small compact opens through every conjugate of \(e\).
If a distribution \(R\) satisfies `OrbitPatch` at \(x\) in dimension \(m\)
for the cells \(x+s^k B\) and the dilation radii of \(s^k\), then
`WhittakerLattices` holds for this \(U\), character, pairing, chart,
point, distribution and dimension.
