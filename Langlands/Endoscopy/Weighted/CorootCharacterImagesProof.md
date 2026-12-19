# Integral coroot images in the fixed centre

`corootCharacterImages` proves `CorootCharacterImagesStatement` from
[FixedCenterCharacters](FixedCenterCharacters.md). It compares the two
lattices in the character calculation of Waldspurger §6.3, pp. 170–171.

Write $V_D=D.Y_{\mathbb Q}$ for the rational cocharacter space of a
based datum $D$, and $j$ for `ψ.push`. Let $p_B$ be the quotient map
by `M.relations` and $p_E$ the quotient map by `relations E s`. Each
kills the action differences and the relevant rational coroot span.
The integral character lattice $X$ is the image of $E.Y$ under $p_E$
after rationalization.

## Maps on the rational quotients

Set $f=a_{\mathbb Q}j^{-1}:V_B\to V_E$. Flatness of $\mathbb Q$ over
$\mathbb Z$ preserves injectivity of $a$. Compatibility of the common
action with $j$ and scalar extension of the equivariance of $a$ give
equivariance of $f$. Taking the sum of the lines in `M.coroots` shows
that $j$ carries the first Levi span onto the second. Since $a$ takes
the first Levi coroots onto all coroots of $E$, the image of the second
Levi span under $f$ is exactly the coroot span of $E$. Thus $f$ induces
$i$ with $i p_B=p_E f$.

For the other direction, choose a linear left inverse $r$ of $f$.
`invariantExtension` forms the average

$$
 F(w)=\frac{1}{|\Gamma|}\sum_{g\in\Gamma}p_B(r(gw)).
$$

Right multiplication permutes the summands, so $F$ is invariant.
For $w=f(y)$ every summand equals $p_B(gy)=p_B(y)$. Thus $Ff=p_B$.
Invariance kills the action differences in $V_E$, and the equality of
spans above shows that $F$ kills the coroot span of $E$. Consequently
`quotientMaps` also gives a map $q$ satisfying $q p_E f=p_B$.

## Restriction to the sum

Suppressing rationalization of integral vectors, we have

$$
 p_E(a x)=p_E f(jx),\qquad p_E(b y)=p_E f(y).
$$

The first equality cancels $j^{-1}j$. The second uses the assumed
integral realization $b$. Applying $q$ gives $p_B(jx)$ and $p_B(y)$,
respectively. Taking images of the two integral coroot spans therefore
gives precisely `M.S₁` and `M.S₂`.

The required homomorphism restricts $q$ to the sum of the two images
in $X$. Applying $i$ after $q$ recovers each displayed character.
By additivity it recovers every element of the sum, proving injectivity
there without any condition on the other central directions of $X$.
