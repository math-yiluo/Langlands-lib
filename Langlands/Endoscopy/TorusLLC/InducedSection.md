# Section products on an induced torus

Let $q:W\to G$ have a normalized section $s$, with $G$ finite, and let
$H\le W$ contain $\ker q$. Then $s(g)\in H$ exactly when $g\in q(H)$.
Restricting $s$ to this image gives `restrictSubgroup`, a section of the
restricted quotient. `restrictKernel` includes its kernel in $\ker q$.
For a homomorphism $f$ from $\ker q$ to a commutative group and $w\in H$,
`transfer_restrictKernel` computes the transfer to $H$ as the product of
$f(s(g)w s(gq(w))^{-1})$ over the $g$ with $s(g)\in H$. This follows by
applying the [section formula](../../GroupTheory/SectionTransfer.md) to
the restricted section and rewriting the product over the subgroup.

Let $E/F$ be a finite extension inside an algebraic closure $\Omega$ of a
characteristic-zero field and $T=\operatorname{Res}_{E/F}\mathbb G_m$.
`inducedCoordinate` evaluates the [identity character](IdentityCharacter.md)
on $T(\Omega)$ using the base change comparison. On $T(F)$ it is the
inclusion of $E^\times$ in $\Omega^\times$. Its value on a cocharacter
evaluated at $x$ is $x$ raised to the [lattice pairing](../../Geometry/Building/CocharacterUniformizerEvaluation.md).
For a projection $\pi:W\to\operatorname{Gal}(\Omega/F)$ and the translate
of the identity cocharacter by $\pi(w)$, that pairing is one if $w$ fixes
$E$ and zero otherwise. Indeed the identity embedding is fixed by the
inverse automorphism exactly in this case.

For the [geometric matching formula](GeometricFactor.md) assume $q$ is
compatible with $\pi$ on a finite splitting field and $H=W_E$ contains
its kernel. Extend the matched rational character along the identity
coordinate to an abstract character of $\Omega^\times$, using
[complex character extension](../../Topology/ComplexCharacterExtension.md).
Compose this extension with `inducedCoordinate`. In the product for the
identity cocharacter, precisely the indices outside $q(H)$ can be
omitted by the zero pairing. The remaining product computes the character
of the transferred geometric units. The conjugating factors cancel at
$w\in H$ because this cocharacter is fixed there. Thus
`matches_induced_transfer` equates evaluation of the matched character
at $u\in E^\times$ with the value of the cocycle at $w$ on the identity
cocharacter whenever the transfer at $w$ is the inclusion of $u$.
