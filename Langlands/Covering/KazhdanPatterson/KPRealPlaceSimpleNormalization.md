# Normalization of the real simple-reflection integral at any argument

Assume the adelic projection is a covering map, the field has a
primitive \(n\)-th root of unity, and the cover coefficients are killed
by \(n\). For an adjacent root at a real place, let \(d\) be the local
real data of the Hecke character attached to the inducing character
on the root power subgroup.
Set \(u(\nu)=d.\mathrm{exponent}/n+\nu_i-\nu_j\).
`kpRealPlaceSimpleNormalization` gives a holomorphic normalized scalar
for the real simple-reflection Lebesgue integral of a smooth adelic
flat family satisfying the induced law. The Weyl lift may be any lift
of a monomial representative supported at the real place. The
evaluation point may be any point of the cover, and the domain is
\(n\operatorname{Re}u(\nu)>-1\).
On \(\operatorname{Re}u(\nu)>0\) the normalization identity uses the
reciprocal real local factors at \(n(\nu_i-\nu_j)\) and
\(1+n(\nu_i-\nu_j)\).

The proof uses the canonical upper unitriangular splitting to identify
the root curve of the cotangent chart. Real Iwasawa decomposition
reduces an arbitrary evaluation point to a point with orthogonal real
component. The positive diagonal factor has an \(n\)-th root, so its
conjugate by the monomial lift projects into the power center. The real
Borel change of variables contributes the inducing multiplier and
the Jacobian. The multiplier is entire in the flat parameter, and
`kpRealFlatNormalization` gives the needed continuation at the
orthogonal argument. A further diagonal rescaling passes from the
lifted quarter turn to any lift of a monomial representative of the
same transposition. The matrix identity `blockRotation_quarterTurn`
expresses that rotation as the transposition followed by a sign on the
second coordinate of the simple root.

`blockRotation_quarterTurn` and `blockRotation_neg_quarterTurn` express
the opposite quarter turns as the adjacent permutation followed by a
diagonal sign. The positive turn has the sign at the second column
and the negative turn has the sign at the first. The first formula
follows from the entries of the rotation matrix. Inverting it and
commuting the sign past the permutation gives the second formula.

The cotangent continuation implements the real rank-one calculation
in Kazhdan and Patterson,
[*Metaplectic forms*](https://www.numdam.org/item/PMIHES_1984__59__35_0/),
§I.6, pp. 101–102, with the inducing root-power character of §II.1,
pp. 109–112.
