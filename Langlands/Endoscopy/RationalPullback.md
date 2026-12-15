# Rational pullback in a twisted group chart

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.5.1, printed pp. 1203–1204, defines the action on automorphic functions
in the discrete spectrum. The source is `moeglin-waldspurger-2016-twisted-stabilization-2`,
SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
The module `Langlands.Endoscopy.RationalPullback` extracts its pointwise
construction. Smoothness, growth and square integrability modulo the split
centre play no role in defining this map on invariant functions.

## Coordinates

Fix a rational base point of the twisted space. Write it as the symbol
$\theta$, also denoting its conjugation action on $G$. Thus
$(a\theta)y=a\theta(y)\theta$. The adelic group and the image of the
rational group are modelled by a group $G$ and a subgroup $\Gamma$.
The automorphism $\theta$ preserves $\Gamma$ in both directions.
For $\delta=d\theta$ with $d\in\Gamma$, $\gamma=a\theta$ with $a\in G$,
and $g\in G$, the equation $g\gamma=\delta t$ says $ga=d\theta(t)$.
Consequently `argument Γ θ d a g` is

$$t=\delta^{-1}g\gamma=\theta^{-1}(d^{-1}ga).$$

The symbols $\delta$ and $\gamma$ are twisted points. The expression
$\delta^{-1}g\gamma$ is defined by that equation in the twisted space.
There is no group law required on twisted points.

## Functions and operator

`Functions Γ` is Mathlib coinduction of the trivial complex line along
`Γ.subtype`. Its elements are functions $\phi:G\to\mathbb C$ with
$\phi(hg)=\phi(g)$ for all $h\in\Gamma$. `rightAction Γ` sends $\phi$
to $g\mapsto\phi(gx)$ at $x$. The map `onQuotient Γ` descends $\phi$ to
the actual left quotient `QuotientIntegration.LeftQuotient Γ`.

For a unitary character $\omega:G\to S^1$ trivial on $\Gamma$,
`action Γ θ hθ ω hω d a` is the complex linear operator

$$ (T_d(a)\phi)(g)=\omega(t)\phi(t). $$

Replacing $g$ by $hg$ multiplies $t$ on the left by
$\theta^{-1}(d^{-1}hd)\in\Gamma$. The definition uses this to check
left invariance of the result, and distributivity and commutativity of
complex multiplication to check linearity. A continuous automorphic
character supplies the algebraic character used here by forgetting continuity.

`TransformsBy Γ A χ φ` means $\phi(zg)=\chi(z)\phi(g)$ for all $z\in A$.
The transport law in `RationalPullbackStatement` uses this condition with
$A$ central, in particular for the split central direction in X.5.1.
