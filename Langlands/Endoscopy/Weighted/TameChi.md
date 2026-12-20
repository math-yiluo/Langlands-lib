# Tame extensions for symmetric roots

For a symmetric restricted root the field of the root has an involution
$\tau$ over the field of its two signs. Kottwitz–Shelstad, *On splitting
invariants and sign conventions in endoscopic transfer*, §3.4, p. 7,
describe the associated quadratic character. Here we construct extensions
for use in the explicit factors of Mœglin–Waldspurger I.2.2, pp. 32–33,
with the unramified choice of I.6.3, p. 164, when available.

Let $L$ be an ultrametric normed field with $\lVert p\rVert<1$ for an odd
prime $p$. `RootCharacter.fixedUnits` is the subgroup of $L^\times$
fixed by $\tau$. `relativeNorm` sends $u$ to $u\tau(u)$. Given a
continuous complex character of the fixed subgroup trivial on these
norms, `exists_tame_of_norm` constructs a continuous extension to
$L^\times$. The extension is inverted by $\tau$, is trivial on principal
units, and is trivial on all units of the valuation ring if and only if
the given character is trivial on the fixed units of that ring. `atZero`
uses value zero at zero as required in the [root factors](RootFactor.md).

The norm of a fixed element is its square. More generally, any continuous
character of exponent dividing two on a subgroup kills its intersection
with the principal units. Indeed, for a principal unit $x$, the
[convergence of powers](../../Shimura/ProPLevels.md) gives
$x^{p^k}\to 1$, while the character values are constant since $p$ is odd.
We quotient by all units when the original character allows it, and by
principal units otherwise. The character descends to the image of the
subgroup in the quotient. [Divisibility of the complex multiplicative
group](../../Topology/ComplexCharacterExtension.md) extends it from that
image. The pullback is continuous since it kills the open subgroup of
principal units. The norm identity gives inversion by $\tau$ on nonzero
elements and the identity at zero holds by definition.
