# A continuous relative determinant on rational points

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.2, pp. 185–186 and II.4.5, pp. 304–305 motivate the use of a relative
discriminant near an equisingular class. This module derives a continuous
function for that purpose from the splitting in `RelativeBlock`.

Let $i:T\to G$ be a homomorphism from a split torus to an affine group of
locally finite type over a field $F$. Write $W$ for the sum of the nonzero
weight spaces in the Lie algebra, $j$ for its inclusion, and $p$ for the
projection onto it along the zero weight space. For an automorphism $\theta$
and $y\in G(F)$ put $A_y=d(\operatorname{Int}(y)\circ\theta)$. Then
`relativeFunction` is

$$
  y\longmapsto \det(1-p A_y j).
$$

If $\operatorname{Int}(y)\circ\theta$ fixes $i$, its differential preserves
$W$. The projection therefore recovers the restriction, giving
`relativeFunction_eq_delta`. For a cocharacter and $F$ of characteristic
zero, `equisingular_iff_relativeFunction` applies the fixed-vector criterion
to the dynamic centralizer. On this same locus `relativeFunction_conj`
proves invariance under twisted conjugation by rational points of the
centralizer. The inner automorphism intertwines the two twisted actions and
preserves the weights. This invariance does not require characteristic zero.
No discriminant interpretation is asserted off the locus where the twist
fixes the cocharacter.

For a nonarchimedean local field, `continuous_adjoint_entry` uses the
finite coordinates of the adjoint representation, following the matrix
calculation in `SimultaneousTransfer.StableDiscriminant`. Each coefficient
of $A_y$ is continuous since the matrix of the inner action has continuous
entries and the factor $d\theta$ is fixed. In a basis of $W$, each entry of
$1-p A_y j$ is a constant minus a coefficient of $A_y$ with the corresponding
coordinate functional composed with $p$. Taking the matrix determinant
proves `continuous_relativeFunction` everywhere on $G(F)$, including at
zeros of the determinant.
