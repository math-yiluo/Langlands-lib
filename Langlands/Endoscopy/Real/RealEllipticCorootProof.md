# Integrating the rank one operators in the twisted sign centralizer

`Langlands.Endoscopy.Real.realEllipticCoroot` proves
`RealEllipticCorootStatement` for every `PairSigns m` and each of its
retained roots. This is a calculation on complex points for the dual
orthogonal group in the setting of [AGIKMS, Appendix E.1, pp. 195–197](https://arxiv.org/abs/2410.13504v3).
The formulas below are derived from the order of the two legs in
`EllipticOddRoots.operator` and the scalar in `EllipticCoroot.F`.
They integrate the normalization of `EllipticCoroot.triple`.

Write the ordinary coordinate pairs as \((p_i,q_i)\) and the final pair as
\((u,v)\). For each root, `Formula` records an action of
\(g=\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\in\mathrm{SL}_2(\mathbf C)\)
on these coordinates, together with its values on the two transvections
and the diagonal torus. The required transvection polynomials are
\(U_X(t)=I+tX+\tfrac12t^2X^2\), with \(X=E\) for the upper transvection
and \(X=F\) for the lower one.

## Long roots

For \(i<j\), each of the following columns transforms by left multiplication
by \(g\). All coordinates outside the indicated planes stay fixed.

| Positive root | First column | Second column | Coroot |
| --- | --- | --- | --- |
| \(e_i-e_j\) | \((p_i,-p_j)^t\) | \((q_j,q_i)^t\) | \(e_i-e_j\) |
| \(e_i+e_j\) | \((p_i,q_j)^t\) | \((p_j,-q_i)^t\) | \(e_i+e_j\) |

`differenceFormula` and `sumRootFormula` expand two-by-two matrix
multiplication at the two affected indices. On a transvection the wedge
formula and `cross_single` evaluate the prescribed polynomial at each
index. The two legs are isotropic and mutually orthogonal, so the quadratic
term vanishes in these cases. Substitution of
\(\operatorname{diag}(a,a^{-1})\) gives the indicated powers on the first
entries and their inverses on the second entries.

## Short roots

Let \(s\) be the product of the final sign and the sign at \(i\).
By `sign_sq` it is \(1\) or \(-1\). The change of coordinates `frame`
uses
\[
  (x,y,z,w)=(p_i,\ v+su,\ -s q_i,\ v-su).
\]
Its inverse recovers \(q_i=-sz\), \(u=s(y-w)/2\) and \(v=(y+w)/2\).
The \(y\)-axis maps to the final line spanned by \((1,s)\), which has
the same twisted sign as plane \(i\). The other final line is fixed.

In these coordinates `symSquare` fixes \(w\) and sends \((x,y,z)\) to
\[
  (a^2x+ab y+b^2z,\quad 2ac x+(ad+bc)y+2bd z,\quad c^2x+cd y+d^2z).
\]
`symSquare_mul` verifies the product law by polynomial expansion.
`short` transports this action through `frame` and leaves every other
ordinary plane unchanged. For the upper transvection the moving triple
becomes \((x+ty+t^2z,y+2tz,z)\), and for the lower one it becomes
\((x,y+2tx,z+ty+t^2x)\). `shortFormula` checks the two polynomials
against the wedge operators in the original coordinates for both values
of \(s\), including the factor \(-s\) in \(F\). The diagonal has weights
\((2,0,-2,0)\) in the new coordinates, giving the doubled coroot \(2e_i\).

## Membership in the centralizer

The two root operators belong to `skewCentralizer r` by the properties of
`EllipticOddRoots.generator` and closure under scalar multiplication.
Consequently \(U_X(t)\) is linear and commutes with the twisted sign.
For \(B=\texttt{cross}\), moving \(X\) across the pairing changes its sign,
so `unipotent_adjoint` gives
\[
  B(U_X(t)x,y)=B(x,U_X(-t)y).
\]
The product law and addition of transvection parameters make \(U_X(-t)\)
the inverse of \(U_X(t)\), which proves preservation of \(B\).
`Formula.compatible` extends these three properties to every group element
by `Matrix.SL2.transvection_induction`.

Finally `Formula.integrate` uses the action of \(g^{-1}\) to form linear
equivalences. Their determinant is a homomorphism to the abelian group
\(\mathbf C^\times\), so it kills the commutator subgroup. This subgroup
is all of \(\mathrm{SL}_2(\mathbf C)\) by `Matrix.SL2.commutator_eq_top`
with \(2\ne0\) and \(2^2\ne1\). Restricting the codomain to `centralizer r`
therefore gives the homomorphism with precisely the three required
`RankOne` identities.
