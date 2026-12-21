# Scalar extension of rational conjugacy classes

Let $E/F$ be a finite Galois extension. Let $M$ over $F$ and $N$ over $E$ be
affine group schemes locally of finite type with an isomorphism $i:M_E\simeq N$.
Write $s$ for `GeometricLie.scalarLie i`, the additive map on Lie algebras
obtained by extending coefficients and applying the differential of $i$.

Suppose $x\in\operatorname{Lie}(M)(F)$ has centralizer represented by a
commutative group scheme. Let $y\in\operatorname{Lie}(N)(E)$ be conjugate to
$s(x)$ over a separable closure of $E$. Choose representatives for the rational
classes inside the two geometric orbits. Assume both class sets are finite of
equal cardinality and $[E:F]$ is coprime to `classModulus` for the original
representatives. Then `exists_scalar_class_equiv` gives a bijection under which
the representative of the image class is $N(E)$-conjugate to the scalar
extension of the original representative.

This is a consequence of the adjoint action on the dual-number kernel and
coprime descent. Base change identifies the adjoint action of $M_E$ at every
coefficient field over $E$ with that of $M$. Naturality under $i$ thus
transports geometric conjugacy. In the other direction pull an element of
$N(E)$ back through $i^{-1}$ and use injectivity of the differential of $i$
to reflect conjugacy to an element of $M(E)$.

For existence, embed the original separable closure into the new one. Extend
a transporter of $x$ along this embedding, transport it through $i$ and compose
with a transporter from $y$ to $s(x)$. Its endpoint is rational and equals
the extension of the original endpoint. The class criterion
`rationalClass_eq_iff` relates it to the chosen representative. If two images
coincide, composing their rational conjugating elements gives conjugacy of
the extended endpoints. Reflection and `class_eq_of_conjugate` give equality
of the original classes. Equal finite cardinalities give surjectivity.
