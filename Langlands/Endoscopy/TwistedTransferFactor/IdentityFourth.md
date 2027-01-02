# The fourth factor for the identity twist

`IdentityFourthStatement` gives $N.\mathrm{det}=1$ for every norm datum with identity source twist in characteristic zero. Thus the KS determinant is the full moving determinant at every source point. Over a nonarchimedean local field the square-root correction is one and `ksFourth` equals `Transfer.deltaIV` on all regular pairs. When the target also has identity twist and the pair has ordinary torus presentations, `ksFourth` equals the complex image of the Langlands–Shelstad factor `TransferFactor.deltaIVOf`.

The groups $G,H$ are affine over $F$, with $G$ locally of finite type. The coefficient $N.\mathrm{det}$ descends the moving determinant on the torus of a geometric chart. The [inner case](IdentityChart.md) applies with conjugating point $1$. The chart automorphism of that torus is the identity, so the moving quotient has dimension zero. The conclusion about the [fourth factor](Fourth.md) assumes also that $H$ is locally of finite type and uses the residue-normalized absolute value. The target twist and the twist on its auxiliary group can both be arbitrary for this calculation. No matching condition enters it.

For the ordinary comparison take $i:T\to G_0$, $j:T_H\to H$, $f:T_H\to T$ and $\gamma_H\in T_H(F)$. The two [presentations](../Transfer/OrdinaryDiscriminant.md) over $K/F$ identify the source point with $i(f(\gamma_H))$ and the projected auxiliary point with $j(\gamma_H)$ over $K$. They include maximality, splitting over $K$ and the root regularity tests. The ordinary determinant comparison then gives the quotient of the Weyl discriminants computed with these roots. This conclusion concerns factor IV alone and does not require a choice of character data.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.5 p. 46, fourth factor with the ambient torus removed.
- `langlands-shelstad-1987-definition-transfer-factors`, SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`, §3.6, ordinary fourth factor.
