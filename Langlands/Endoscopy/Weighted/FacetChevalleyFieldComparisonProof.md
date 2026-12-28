# Transport of Chevalley points and Lie kernels by matrix entries

`LeviCoordinates.chevalleyFieldComparison` proves
`ChevalleyFieldComparisonStatement`. Write $C(B)$ for the subgroup generated
by the torus and root matrices over a coefficient algebra $B$, and $H$ for
a Chevalley group scheme over a field $k$ with these matrices.

## Field points

The embedding of $H$ into the general linear group gives an injective
matrix map on $B$-points. Its range contains $C(B)$, since torus and
root parameters give actual points with the prescribed matrices
(`chevSub_le`). For $B=k$ algebraically closed, the reverse containment is
the geometric-point property of the Chevalley group, translated by
`mem_chevPoints_iff_affine`. Thus `pointEquiv` identifies $H(k)$ with
$C(k)$. Composing both such identifications with `CommonChevalley.groupEquiv`
gives the required group equivalence and the formula for its matrices.

## Tangent vectors

`lie_range` characterizes the image of the Lie matrix map by

$$
M\in\operatorname{im}(\operatorname{lieMat}_H)
\quad\Longleftrightarrow\quad
1+\varepsilon M\in C(k[\varepsilon]/(\varepsilon^2)).
$$

For the forward direction, the dual-number matrix of an identity tangent
vector $z$ equals $1+\varepsilon\operatorname{lieMat}_H(z)$ by reduction
and extraction of the second coefficients. To prove subgroup membership,
`weight_induction` uses the decomposition into weights of the split torus.
The zero weight lies in the tangent image of the torus by self-centralization.
Every other nonzero weight space belongs to a root, and lies in the tangent
image of its represented root subgroup. Thus `weight_mem` reduces membership
to the torus and root matrix formulas. Addition of tangent vectors is
multiplication of their dual-number points, so membership extends to all
vectors (`tangent_mem`).

Conversely, `chevSub_le` lifts $1+\varepsilon M$ to a point over the dual
numbers. Its reduction has identity matrix and hence is the identity by
injectivity. Its second coefficient matrix is $M$.

The field isomorphism extends to dual numbers by acting on both coefficients.
The common Chevalley data identify the two subgroups over these rings by
`CommonChevalley.map_chevSub`. By `matrixUnit_map`, this identification
carries $1+\varepsilon M$ to $1+\varepsilon e(M)$ with $e$ applied entrywise.
The criterion therefore identifies the ranges of the two injective Lie
matrix maps. Pulling back the entrywise additive equivalence along these
injections gives the desired additive equivalence by `transport`.
