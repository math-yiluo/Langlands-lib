# Fixed points of a toral Levi action on the radical

`RadicalFixedStatement` concerns `LeviCoordinates` over a nonarchimedean local field of characteristic zero. For a rational Levi point $y$ satisfying `L.Toral y`, let $a$ be `L.action y` on the unipotent radical $U$. For every test scheme $S$ over the field, the only $x\in U(S)$ with $a(x)=x$ is the identity. The theorem `radicalFixed` proves this assertion.

This is a consequence of the centralizer and radical conditions in `LeviCoordinates`. The proof of `LeviCoordinates.fixed_eq_one` uses only the ambient torus condition in `L.Toral y`. The auxiliary lemmas work with a characteristic-zero field equipped with a topology and affine ambient and Levi schemes. The additional local field and finite type assumptions on the ambient and Levi schemes in `RadicalFixedStatement` match the setting of `LeviJacobianStatement`.

Represent the fixed subgroup of $a$ by a closed subgroup $j:H\to U$ using `endomorphismFixedSubgroup_isClosedRepresentable`. Then $H$ is affine of finite type and unipotent by `unipotentClosedSubgroup`. Hence `charZeroUnipotentConnected` makes $H$ connected. Write $i:U\to G$ for the composite of the radical and parabolic inclusions. The compatibility `L.square` and $a\circ j=j$ imply that $i\circ j$ takes values in the fixed subgroup represented by the ambient centralizer $Z$ at `L.chart.j y`. The subgroup range criterion gives a homomorphism $H\to Z$ over $G$.

Connectedness factors this homomorphism through $Z^\circ$ by `IdentityComponent.factor`. Since $Z^\circ$ is a torus, `IsUnipotent.hom_eq_zero_of_isTorus` makes the factor trivial. Thus $i\circ j$ is trivial. Every fixed $S$-point comes from $H(S)$, and cancellation of the monomorphism $i$ gives the claim.

`LeviCoordinates.lie_fixed_eq_zero` applies this result to a dual-number point in the kernel of reduction to the base field. The linear action `Lie.targetMapLinear` acts on that point by postcomposition with $a$. The identity point is zero in the additive Lie algebra, so a fixed tangent vector vanishes.
