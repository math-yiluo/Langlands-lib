# Lie coordinates via Weil evaluation and local anisotropic classification

`Langlands.GroupScheme.localAnisotropicLie` proves `LocalAnisotropicLieStatement`.

## Weil evaluation on tangent points

Let $W=\operatorname{Res}_{E/K}H$ for a finite field extension $E/K$ and an affine
group $H/E$ locally of finite type. The proof of `weilLieCoordinates` factors the map
from $\operatorname{Lie}(W)$ to $\operatorname{Lie}(H)$ into three maps.

1. Extend the coefficients of the dual numbers from $K$ to $E$.
2. Identify the resulting tangent point with one on $W_E$ using the inverse of
   `Lie.kernelBaseChangeLieEquiv`.
3. Apply the differential of evaluation $W_E\to H$.

The first map is semilinear over $K\to E$ and the other two are $E$-linear. The bracket
identity for coefficient extension and the Lie properties of the last two maps give
bracket compatibility. On the underlying multiplicative kernels, the composite is the map
of `Langlands.Geometry.Building.weilLieEvaluation_bijective`, which gives bijectivity.

## Application to an anisotropic group

Apply `simplyConnectedAlmostSimpleWeilRestriction` to obtain a finite separable extension
$E/K$ and a simply connected absolutely almost-simple $H/E$ with $G\simeq W$.
By invariance of split rank under isomorphism and `affineWeilSplitRank`, $H$ has split
rank zero. Equip $E$ with its local field structure and apply
`localAnisotropicSimplyConnectedClassification` to identify $H$ with
$\operatorname{SL}_1(D)$ for a central division algebra $D/E$. Applying Weil restriction
to this identification gives the desired presentation of $G$.

Differentiate the presentation, apply the preceding evaluation map for
$\operatorname{SL}_1(D)$ and use `CentralSimpleUnits.normOneLie` to take the coefficient
of $\varepsilon$. With $D$ viewed over $K$ via $E$, the composite is a $K$-linear
bijection. The tangent point formula follows from the evaluation formula and the
norm-one coordinates. The bracket identities in the three steps give the commutator in $D$.
