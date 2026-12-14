# Detecting nonzero vectors under upward translation

`GKModule.HasDetectingTensorProjection X F Y` asks for a projection from
$X\otimes F$ to $Y$ with an intertwining section. Their composite on the
tensor product must act by an element of the enveloping center. For each
nonzero $x$ some $x\otimes f$ must have nonzero projection. This condition
lets one translate a nonzero submodule without losing all its vectors.

`GKModule.detectingTensorProjection_of_splittings` deduces detection from
central splittings in both directions and scalar central action on $Y$
with the character of the upward splitting. Under tensor adjunction the
reverse section $X\to Y\otimes F^*$ gives an intertwiner $T:X\otimes F\to Y$.
The upward central projector acts as the identity after applying $T$.
Thus if the projection kills every $x\otimes f$, so does $T$. Evaluating
the reverse section on $x$ gives zero by finite dimensional duality, hence
$x=0$ since this section is injective.

`Zuckerman.detectingTensorProjection_lowestVermaGKModule` applies this
argument in every cohomological degree for the lowest Verma modules with
parameters $\lambda$ and $\lambda+\mu$. Here $\lambda$ determines the
positive system, $\lambda-\rho$ and $\mu$ are analytically integral, and
$F$ is finite dimensional with a cyclic full highest weight vector of
weight $\mu$. Both Verma splittings pass to cohomology by the tensor
identity and transport of central splittings along equivalences.
