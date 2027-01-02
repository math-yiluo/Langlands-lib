# Images from every induced torus above depth one quarter

Let $F$ be a nonarchimedean local field of characteristic two containing a
root of $X^2+X+1$, with uniformizer $t$. Write $K=F^{\rm nr}$ and $a$ for
the image of $t$. Assume the finite Galois field $D/K$ and $v\in D$
satisfy `IsQuartic K D a v`. In particular $v^4+v=a^{-1}$ and the four
translations act on $v$. Let $T$ be the norm-one torus for $D/K$.

`LowerImagesStatement` asserts that for every $r>1/4$ and every
$y\in\texttt{inducedTorusStandardImages}(F,T,r)$,
$$
(\operatorname{coord}(y)-1)/a
$$
is integral over `fixedFieldIntegers F`. Equivalently the unit is one
modulo $a\mathcal O_D$. The subgroup is the supremum of the images of
`localGeometricCharacterCongruence` over all induced $K$-tori and all their
homomorphisms to $T$.

This is the induced part of the lower-group obstruction in
`notes/errata/kaletha-prasad-2023-bruhat-tits-new-approach.md`, extended
from $1/3$ to every $r>1/4$. The permutation lattice argument there gives
products of Galois differences of units of standard depth $r$. For
$u=v^{-1}$ these units are one modulo $u^2$, since $4r>1$. The translations
fix $u^2$ and $u^3$ modulo $u^4$ in characteristic two, so the differences
are one modulo $u^4$, which generates $a\mathcal O_D$. The range above or
equal to one also follows by monotonicity of the induced image subgroups.

For the standard filtration and its role at shallow depths see
Kaletha–Prasad, *Bruhat–Tits Theory* (2023), Definitions B.5.1 and
B.10.8(2), with the correction of 1 November 2024, p. 50, specifying the
base field of the induced tori.
