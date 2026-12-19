# Comparison on a fixed matching stable class

Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4 (5)–(6),
p. 154, refines the rational orbits for the passage to the simply connected
cover. This module isolates the calculation within one matching stable
class. The [absolute product](ExtendedCharacter.md) is evaluated on the
given torus data with the common root coordinates. The
[Lie factor](LieOrbitFactor.md) has base value $B$ at $x$.

`OrbitEmbedding` is an equivariant map from the geometric simply connected
cover $S$ of the descended centralizer to the ambient simply connected
group. Its restriction to the stabilizer is the descended torus map in the
pinned coordinates. For a transporter $g$ taking $x$ to a rational point,
`embedded` computes the image of the Lie cocycle $g^{-1}\sigma(g)$.
`locallyConstant` follows from local constancy of the Galois orbit map, and
`class_eq` identifies its class with the one used in the Lie factor.

Given [transport of the pinning](PinnedTorus.md), the absolute product
varies by the restricted pairing character on this class, provided the left
multiplier on the rational twisted space belongs to the kernel of the
extended character's underlying group character. The Lie value varies by
its character on the same class. `compare` uses equality of characters and
cancels the base value. `compare_dual` obtains that equality from
[adjointness](DescendedTorusPairing.md), projection of the endoscopic
element and the given identification of the Lie character. Thus the scalar
is the base absolute product divided by $B$. `scalar_one` applies when the
two base arguments belong to the prescribed cosets, $B=1$ and the
[adapted torus calculation](UnramifiedPairing.md) gives value one.

`RationalLifts` records geometric lifts of rational adjoint elements,
multiplicative modulo the center. Since central elements act trivially on
the base point, the adjoint character is independent of the lift. Its
inverse defines `weight` on the rational group. `factor_inverse` computes
the effect of $a^{-1}$ acting on the Lie variable. Hence `compare_refinement`
uses the very same [representative](SimplyConnectedOrbits.md)
$a^{-1}X_{\mathrm{SC}}a$ as the integral in (5). The formula immediately
after (5) prints the opposite conjugation. The choice here also agrees with
Waldspurger, *L’endoscopie tordue n’est pas si tordue*, §3.11, p. 42.

The result requires the indicated embeddings, torus transport and action
on rational points. Identification of `weight` with the ambient twisting
character and comparison of base scalars for different stable classes are
separate mathematical issues.
