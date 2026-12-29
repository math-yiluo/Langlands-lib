# Keeping the inclusion of the vector stabilizer

For an affine locally finite type group scheme $G/F$ and $x\in\mathfrak g(F)$, suppose $i:H\to G$ represents the full centralizer of $x$. The isomorphism `vectorStabilizer` identifies $H$ with the stabilizer fibre of the rational vector section. Its composite with the fibre inclusion and the canonical identification $G_{\mathrm{id}}\simeq G$ is $i$.

This refines the fibre comparison in `CompletedStableOrbit`. Pull back the represented centralizer along $\operatorname{Spec} F\to\operatorname{Spec} F$ induced by the identity field extension. The scalar extension formula for the centralizer and the fibre description give two representations of the same subgroup functor. The canonical comparison commutes with their maps into the group. After identifying the base morphism with the identity, the map from the identity test is itself the identity, and naturality of the identity pullback isomorphism gives the asserted composite.

For any separated action with a fibre identification satisfying this composite equation, `coefficientStabilizer_points` shows that the coefficient stabilizer equivalence sends a point $z$ to the stabilizer element with underlying point $i(z)$. This follows by evaluating the composite on $z$. In particular, the comparison for vector sections keeps the original coordinates of the torus inside the ambient group.
