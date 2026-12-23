# The split centre on the untwisted induced space

`InducedCentreStatement` gives the central identity for the right action at parameter zero on the completed discrete inducing space of any inducing parabolic. If $z$ belongs to the positive split centre of the ambient group, then $\rho(z)y=y$ for every vector $y$. The hypothesis on the action is `IsRightAction`. No section model or choice of character is required as input.

This property is used to study the untwisted operator before the character normalization of the proper terms in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II, X.5.1, pp. 1205–1206. It follows from the existence of the continuous section model and the central translation formula in `InducedSliceStatement`. In particular, for a realized action with character $\xi$, the underlying right action satisfies the identity even at $z$ with $\xi(z)\ne 1$.
