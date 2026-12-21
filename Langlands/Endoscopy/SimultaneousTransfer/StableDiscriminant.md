# Local constancy of the projected discriminant

Write $D_y=1-\operatorname{Ad}(y\varphi)$ for the displacement on the Lie algebra upstairs. For $q$ on the slice at $p$, the ratio $qp^{-1}$ belongs to the commutative full centralizer of $p$. Inner conjugation by this ratio fixes the centralizer as a group scheme. By `fixedTangent`, its neutral tangent space is $\ker D_p$, which is therefore contained in $\ker D_q$.

This comparison descends. Lift a fixed tangent vector downstairs to a vector $X$ upstairs using smoothness of the projection. Then $D_p X$ is in the Lie algebra of the central kernel, on which the twist acts trivially. Thus $D_p^2 X=0$, so $D_p X=0$ by semisimplicity (`TwistedSemisimple.ker_displacement`). The comparison upstairs implies $D_q X=0$, which projects to the required inclusion. Interchanging the points gives equality.

Choose a basis of the quotient by the fixed kernel at the projected center and lift its vectors once. For every parameter apply the displacement to these lifts, project to the fixed quotient and take the determinant in the chosen basis. Whenever the kernel agrees, this gives exactly `movingDet` by `det_from_lifts`. The auxiliary determinant varies continuously since every scalar coordinate of the adjoint differential does. In fact the inner part of the differential acts in finite Lie coordinates by the rational matrices of the adjoint representation, whose entries are continuous.

At the center the determinant is nonzero by semisimplicity downstairs. The residue normalized absolute value is locally constant away from zero. Restricting the auxiliary determinant to the slice and taking the square root gives `discriminant_near`.
