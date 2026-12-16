# Intertwining on the common power subgroup

For a parabolic presentation $D$ let $q:P\to L$ record the inducing Levi action and $b:P\to\prod_i B_i$ its block projections. Given $\alpha:H\to L$ and $\beta:H\to\prod_i B_i$, `KPLeviPresentation.ScalarFactorization` requires a **common** $h\in H$ for each $p\in P$ such that
$$q(p)=\alpha(h)u,\qquad b(p)=\beta(h)s$$
for some $u\in U$ and $s\in S$. The intended $H$ is a product of determinant-power subgroups. This definition and the argument are algebraic.

`ScalarFactorization.hasTensorMap` starts with a weighted evaluation $E$ into an irreducible inducing representation $\sigma$, whose value on $x$ is nonzero and $U$-fixed. It assumes the external tensor of block representations is irreducible and has nonzero $S$-fixed vectors. The images of $\alpha,\beta$ have finite index and generate their respective groups together with their centralizers. The subgroups $U,S$ lie in those centralizers and have finite orbits on vectors. Under these hypotheses, a nonzero $H$-intertwiner **from** the tensor into the inducing representation gives a weighted tensor map on the original representation, nonzero on $x$. This direction of the input map is motivated by `IsGenuineMetaplecticTensorProduct`.

`KPScalarGeneration.normal` proves normality by cancelling the commuting factor in each conjugation. `KPScalarGeneration.semisimple` then uses Clifford restriction to the image and pulls back along the surjection onto that image. In `KPScalarGeneration.reverse`, take an invariant complement of the kernel of the input map. Restriction to the complement is injective and `TensorDecomposition.exists_intertwining_retraction` supplies an equivariant retraction. Composing with inclusion gives a nonzero map in the desired direction, since the kernel was proper.

Apply `KPScalarGeneration.exists_fixed_intertwiner` to this reversed map at $E(x)$. In the composite of the resulting map with $E$, source invariance removes the factor $u$ while target fixedness permits insertion of $s$. Equivariance for the common $h$ thus proves exactly the weighted transformation law of `HasTensorMap`.
