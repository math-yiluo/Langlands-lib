# Integral root parameters and the tangent lattice

For the unramified pair in Halleck-Dubé, Lemmas 16.20 and 16.21
(pp. 158–160), the separation of root coordinates requires detecting a
nonintegral parameter in a group of integral points. The calculation here
derives this test from the Lie lattice. It also works over the valuation
ring of the separable closure, where discreteness is unavailable.

Let $R$ be a valuation ring with fraction field $K$. Let $N$ be an integral
model of $G$ and $w:\mathbb G_a\to G$ a homomorphism over $K$. Write $X_w$
for the image of the standard tangent vector under its differential.
`PinnedOrbit.rootParameterLattice` is the $R$-submodule of $K$ obtained by
pulling the model Lie lattice back along $s\mapsto sX_w$.

`rootPoint_iff_tangent` assumes that $N$ is reductive with a closed
fibrewise maximal split torus identified generically with the torus of a
split pinning. If $w$ is equivariant for a root of that pinning, then
$w(s)$ is integral exactly when $s$ lies in this submodule.

To see this, identify the root in the model datum by uniqueness of the
root datum. Take a model root parametrization $u$ for that root.
Equivariance expresses $w$ as the generic map of $u$ precomposed with
multiplication by some $c\in K$. Both the point and the tangent test thus
reduce to $cs\in R$. For points this follows from closed immersion. For
tangents, `generic_root_primitive` uses the valuation ring property. If a
nonintegral scalar carries the tangent into the lattice, its inverse is in
the maximal ideal. Injectivity of the Lie map to the generic fibre then
makes the model tangent divisible by that inverse, contradicting
`IntegralModel.targetMap_ne_smul_of_mono`.

For the toral Levi model, suppose the Levi pinning is integral, the root
maps have coefficients one, and a normalizer representative carrying a
simple root to the desired root is integral. `upper_primitive` transports
primitivity of the simple vector by its adjoint action. Consequently
`LocalLevi.ToralModel.upper_integral_iff` identifies the integral parameters
of the transported upper root group with the elements of nonnegative
extended additive valuation.
