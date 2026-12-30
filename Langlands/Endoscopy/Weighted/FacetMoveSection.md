# Integral realization of a move at rational positions

For a chart $C$ realizing a transport, suppose a geometric point $q$ fixed over the tame field carries the filtration at $v$ to the filtration at $w$, with the reverse inclusion for $q^{-1}$. Under the rank and prime bounds, `Move.integral` realizes this move in any given origin model. It produces shifts $h,j$ with the prescribed **root** valuations at $v,w$ and an integral section representing
$$
C(j) q C(h)^{-1}.
$$
Here $C(h)$ denotes the image of the torus point under `Chart.point`. Neither position is required to have tame values.

## Correcting character valuations

`FullShift` specifies valuations on every weight. The proof of `exists_full` uses the basis construction of `FacetValuationShift`. Choose units in the separable closure with the required valuations on a basis, extend the assignment multiplicatively, and use split torus duality. The valuation identity extends by integral linearity. By `OriginMove.eval_chart`, this gives the prescribed value on the restriction of each geometric character as well.

The central correction adapts `OriginMove.adjust` in `FacetMoveAdjustment`. Write $r$ for restriction of geometric characters to the chart torus and $f$ for their valuations on $q$. The latter form an additive map with tame denominators by `OriginMove.tame_val`. Choose a positive integer $m$ clearing the denominators of $v-w$ on the weight lattice by taking a product over a basis. Then
$$
b=m\big((v-w)\circ r-f\big)
$$
has tame denominators even if $m$ is divisible by the residue characteristic. The rank and prime bounds make the order of the relevant Weyl group prime to this characteristic. `OriginMove.central_extension` extends $b$ to a functional $u$ vanishing on the roots. Transport this functional to the chart coordinates and set $z=w+u/m$. It agrees with $w$ on the roots and satisfies $z\circ r=v\circ r-f$. Thus full shifts for $v,z$ make all geometric character valuations of the shifted element zero.

## The lattice condition

Both shifts transport their split bounds to those at the origin by `Chart.ValuationShift.splitBound_iff`. Apply the two hypotheses on $q$ and its inverse between them to obtain equivalence of the depth-zero origin bounds. Together with the character valuations, this gives membership in the integral points by `Chart.OriginModel.mem_integralPoints`.
