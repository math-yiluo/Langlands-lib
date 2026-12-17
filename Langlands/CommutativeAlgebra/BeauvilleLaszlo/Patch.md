# Flat algebras over a principal patch

For maps $u:A\to L$ and $v:A\to B$, `Patch u v` requires an element $t$
regular in $A$, with $v(t)$ regular in $B$, such that $L$ is the localization
of $A$ away from $t$. It also requires a common quotient $B\to R$ presenting
$R$ as $B/(v(t))$ and, by composition with $v$, as $A/(t)$. This is the
ring diagram obtained by restricting a Cartier patch to an affine open
with an equation for the divisor. The formulation in terms of actual
arrows makes it possible to apply the results to maps on sections.

## Gluing objects

Suppose $X$ is a flat $L$-algebra and $Y$ a flat $B$-algebra. Suppose
there is a compatible overlap algebra $Z$ identifying $B\otimes_A X$
with $L\otimes_A Y$. If $P$ is a ring pullback of $X,Y$ over $Z$ with
compatible structure map from $A$, `Patch.flat` shows that $P$ is flat
over $A$ and that extension to $L$ and $B$ recovers $X$ and $Y$.

The proof translates pushouts to module base changes by
`pushout_iff_baseChange` and identifies extension by $L$ with localization.
Multiplication by $t$ is bijective on $X$, and $X$ is flat over $A$ by
transitivity. The elementwise pullback criterion now supplies the inputs
of `flatPatching` in the module `Flat`. Its two conclusions about extension
of scalars translate back to ring pushouts, and it gives flatness directly.

## Recovering the base and its flat extensions

Given a ring pushout $K$ of $L$ and $B$ over $A$, `Patch.pullback` proves
that $A$ is the pullback of these rings over $K$. Regularity gives
injectivity of $A\to L$ and $B\to K$. Write a compatible element of $L$
as $a/t^n$, and denote the corresponding element of $B$ by $b$. Then
$v(t)^n b=v(a)$ already in $B$. If $n>0$ the common quotient implies
$t\mid a$. Divide and cancel $v(t)$ in $B$. Induction gives $a=t^n c$
and $b=v(c)$, as required.

Finally `Patch.pullback_flat` proves the pullback assertion after any flat
extension $A\to P$. Apply `pushout_pullbacks` in `Square` to the original
pullback and the canonical pullback of the extended cospan. The comparison
from $P$ is a pushout of an identity map, hence an isomorphism. This is the
ring calculation for gluing maps from a flat affine scheme.
