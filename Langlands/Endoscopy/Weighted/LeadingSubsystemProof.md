# The leading centralizer in rational chart coordinates

`leadingSubsystem` proves `LeadingSubsystemStatement`. The geometric part identifies the image of the differential of the given closed presentation $j:H\to G$ of the centralizer of $z$. The rational part descends that image and compares the stabilizers needed for the quotient in leading localization. The statement page describes the application.

## Geometric support

Write $K=F^{\mathrm{sep}}$. Extend $z$ to $K$ and write its chart coordinates as $(Z,0)$. The chart supplies a toral tangent $\xi$ in the pinned frame whose conjugate is this vector. Base change of the element centralizer and transport by the inverse inner automorphism give a presentation of the centralizer of the pinned vector. The linear equivalence `Facet.Chart.Placement.move` takes its tangent image to the image of $dj$ over $K$. This follows from functoriality of the differential and its compatibility with scalar extension.

In the pinned frame, `Lie.adjointDifferentialFamily_targetMap_targetMap` gives vanishing on all toral tangents. On the root vector indexed by $a\in R$, `Lie.adjointDifferentialFamily_targetMap_of_mem_weightSpace` gives multiplication by the character differential. The tangent condition and `coordinates_apply` identify this scalar with $Z(\alpha_a)$. By linearity, `diagonal` computes the differential on the chart expansion of $(X,b)$ as the expansion of

$$
\left(0,\bigl(b_a Z(\alpha_a)\bigr)_{a\in R}\right)
$$

in that frame. The Lie algebra of the element centralizer is the kernel of this differential. Injectivity of the coordinate equivalences and the hypothesis on the vanishing roots give `centralizer_root_support`, namely $b_a=0$ for every $a\in R\setminus S$ as the necessary and sufficient condition for membership.

The chart torus fixes $(Z,0)$, hence lifts pointwise to the given representative over $K$. With the split Weyl group order invertible in $K$, `toralLieCentralizer` gives connected reductivity of the conjugated presentation over $K$. Reflection along the field extension gives connected reductivity over $F$. These facts together with closedness and $S\subseteq R$ give `Chart.Subsystem`.

## Rational lifts

For a rational vector $y$, `Coordinates.spec` identifies the geometric expansion of its coordinates with its scalar extension. If the support condition holds, choose a preimage over $K$. The differential of $j$ is injective and commutes with coefficient automorphisms, so every such automorphism fixes the preimage. Descent of the fixed Lie kernel gives a rational lift. Injectivity of scalar extension verifies its image, and injectivity of $dj$ gives uniqueness. Conversely, extending any rational lift gives the geometric support condition, which reflects back to the tame field.

## Stabilizers

Suppose $dj(b)$ is toral and the sum $z+dj(b)$ is regular on $R$. The chart identifies the roots of the split pinning with $R$, so the product of their evaluations on the sum is a unit in $K$. After undoing the chart conjugation, `GeometricLie.mem_range_of_toralVector_fixed` puts every geometric stabilizer point of the sum in the pinned torus. Returning to the chart shows that it fixes $z$. Injectivity of scalar extension gives the corresponding inclusion of rational stabilizers.

By `RationalLie.stabilizer_eq_elementCentralizer`, every rational point fixing $z$ lifts to $H(F)$. For a lift $g$, equivariance of $dj$ and cancellation of the fixed summand $z$ reduce the condition of fixing the sum to $dj(g\cdot b)=dj(b)$. Injectivity now gives exactly the stabilizer of $b$ in $H(F)$, proving the claimed equality of subgroups after taking its image.
