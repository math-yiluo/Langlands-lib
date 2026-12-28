# Rational points on the norm quotient

`NormRationalStatement` asserts that over a separable closure of a field of characteristic zero, the [norm projection](NormProjection.md) from a torus is onto on geometric points and its fibres are the twist classes. A class is Galois invariant if and only if its image comes from a unique ground-field point of the quotient.

Write $K/F$ for the separable closure, $\theta$ for an automorphism of $T$ over $F$, and $p:T\to U$ for a morphism satisfying `IsNormProjection`. For $t,t'\in T(K)$ the equality $p_K(t)=p_K(t')$ is equivalent to the existence of $u\in T(K)$ with $t\theta(u)=t'u$. This is `TwistEquivalent`. The predicate `RationalModuloTwist` says that $t$ is equivalent to every inverse Galois conjugate. Descent of $p_K(t)$ means the existence of a point $d\in U(F)$ with `rationalBaseChangePoint` equal to `normPoint K p t`.

These are the geometric fibre and Galois descent consequences of the [abstract norm quotient](TorusQuotient.md) used in KS §3.2. In characteristic zero the separable closure is algebraically closed. A rational class need not come with a representative in $T(F)$.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §§3.2–3.3 pp. 26–27, the abstract norm for abelian groups and the torus identification before (3.3.1). The universal property and point sequence express the quotient in terms of character lattices.
