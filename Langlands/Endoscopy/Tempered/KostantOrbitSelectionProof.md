# Identification of the incident representative via the rational slice

`Langlands.Endoscopy.Tempered.kostantOrbitSelection` proves
[KostantOrbitSelectionStatement](KostantOrbitSelectionStatement.md).
Let $\varphi:G\simeq M(F)$ and $A:V\simeq\mathfrak m(F)$ be the given
identifications. The point $\rho(g)$ is the extension of the coefficient
point of the rational section $\varphi(g)$, so `GaloisPoint.conjugate_extend`
shows that it is Galois fixed. Equivariance of $A$ and
`GeometricLie.extend_smul` give $J(g\cdot y)=\rho(g)\cdot Jy$.

## Transporters

Write $H$ for the image of the regular Cartan vector under Lie base change.
Choose $d$ with $d\cdot JX_{i_0}=H$. Because $JX_{i_0}$ is fixed,
$\sigma(d)d^{-1}$ carries $H$ to $\sigma H$. Apply
[stableKostantChart](StableKostantChartProof.md) and pull the rational slice
point back along $A$ to obtain $y\in V$. We have $g\cdot Jy=H$ for some
geometric $g$. Choose $d_i$ with $d_i\cdot JX_i=H$ for every $i$. Then
$$
  (d_i^{-1}g)\cdot Jy=JX_i.
$$
The endpoint is fixed, so $d_i^{-1}g$ defines a `StableOrbit.Transporter`.
This requires no Galois invariance of the transporter itself.

## The index in the rational row

Equip $\mathfrak m(F)$ with its module topology. By
[rationalKostantRay](RationalKostantRayProof.md) the sequence
$s^{2n}(\alpha(s^n)\cdot Ay)$ converges to $Ax$, since $Ax$ is the unique
rational lift of the lowering vector. In `orbit_index`, continuity of
$A^{-1}$ from the module topology transfers this limit to $V$.
If $y=h\cdot X_i$, the transferred terms are
$$
 s^{2n}\big((\varphi^{-1}(\alpha(s^n))h)\cdot X_i\big).
$$
The inverse of the displayed group element witnesses membership in the
range used by the incidence hypothesis. Hence $x$ is in its closure and
$i=i_0$. Coverage applied to $y$ gives at least one such index, which must
therefore be $i_0$. This proves both directions of the orbit criterion.
