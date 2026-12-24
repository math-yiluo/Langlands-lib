# Connected fixers for setwise stable apartment subsets

Let $G$ be connected reductive over a nonarchimedean local field $F$,
let $K$ be its maximal unramified extension, and take building data $B$
for $G_K$, a semilinear apartment action, and an unramified zero datum.
Let $\Omega$ be a nonempty subset of the apartment, bounded above under
every real affine function and preserved as a set by every Galois element.
Write $Y$ for its image in the reduced building.

`PrasadStableSubsetStatement` asserts the existence of full models and
their relative identity components over both integer rings, with an
`UnramifiedComponentModelRecovery` identifying the base changes and
respecting the inclusions. Over $\mathcal O_K$ the full model has points
$G(K)^1\cap\operatorname{Fix}(Y)$, where $G(K)^1$ is the kernel of the
valuations of the rational characters over $K$. The neutral model has points

$$
 G(K)^0\cap\operatorname{Fix}(Y)
   = \bigcap_{x\in\Omega} G(K)_{x,0}.
$$

Here $\operatorname{Fix}$ is pointwise, $G(K)^0$ is computed by the zero
datum, and the right side uses the actual depth-zero Moy–Prasad groups
of $B$, with a proof that the apartment centralizer is a torus. Over
$\mathcal O_F$ the neutral points are precisely the inverse image of
this subgroup under extension $G(F)\to G(K)$.

This is an internal combination of `unramifiedParahoricModel`,
`unramifiedNeutralModelDescent` and the singleton comparison
`zeroPoints_inf_fixer_eq_moyPrasad_of_sharpComparison`. It extends the
fixed-subset construction to actions which may permute the points.
