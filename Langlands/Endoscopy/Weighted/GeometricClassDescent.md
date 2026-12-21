# Rational Lie classes under coprime Galois extensions

Let $M$ be an affine group locally of finite type over a field $F$ and
$\Omega$ a separable closure of $F$. Fix a rational Lie element $x$ with
finitely many rational classes in its geometric orbit and choose geometric
transporters representing these classes. `GeometricLie.classModulus` is the
modulus of this list in `TransporterNorm`. It is positive since local
constancy on the compact Galois group gives finite orbits on $M(\Omega)$.

Suppose a commutative group scheme represents the centralizer of $x$.
`GeometricLie.class_eq_of_conjugate` proves that two of the chosen Lie
endpoints conjugate under $M(E)$ have the same original rational class
if $E/F$ is finite Galois and its degree is coprime to the modulus.

The geometric stabilizer is commutative by `centralizerEquiv`. Embed
$E$ in $\Omega$. The kernel of the restriction map from the absolute
Galois group to $\operatorname{Gal}(E/F)$ has index $[E:F]$ and fixes
the image of the conjugating element. Naturality of the adjoint action
and `extend_tower` show that this image transports the original geometric
endpoints. The conclusion follows from
`StableOrbit.rationalClass_eq_of_index` and the class identities for
the chosen representatives.
