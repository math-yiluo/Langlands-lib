# Integral torus cocycles at a rational translate

This extends the integral support calculation of `IntegralPositionClass` for the order-one comparison in Halleck-Dubé, Lemma 16.20 (pp. 158–159). It permits the distinguished representative $y$ to lie outside the model lattice.

An `IntegralOrigin` chooses a rational $a$ for which $a\cdot y$ lies in the lattice and has a transitive integral geometric class over the maximal unramified extension. If $j$ represents the centralizer of $y$, then $j_a=\operatorname{Int}(a)\circ j$ represents the centralizer of $a\cdot y$. We still use the original torus for the cohomology invariant.

Suppose an unramified transporter $d$ has defects given by a torus cocycle through $j_a$. The transporter from $a\cdot y$ over the separable closure is given by $d^{-1}$. Right multiplication by the rational image of $a$ gives a transporter from $y$ to the same endpoint. The change of embedding cancels this multiplication in the centralizer cocycle by `centralizerCocycle_shift`.

`image_baseSupport_at` identifies the image of the supported classes under the original class invariant with those classes represented by unramified cocycles in the units for $j_a$. For the forward inclusion, transport a supported endpoint to the chosen integral origin and lift its defects. Conversely, integral boundary descent gives an integral $d$ from a cocycle in these units. The endpoint obtained by applying $d^{-1}$ to $a\cdot y$ is integral, and its rational class has the prescribed invariant by the same transporter calculation.
