# Haar scaling on the regular split orbit

`splitOrbitScaling` proves square homogeneity by measuring the action of a
dilating torus element on the stabilizer. The following intermediate result
also applies independently of the choice of quotient measure.

## The two Haar moduli

`splitOrbitModulus` chooses $u$ in the split torus with $uYu^{-1}=t^2Y$
using `splitDilation`. Conjugation $\alpha$ by $u$ preserves the stabilizer
$S$ of $Y$, since scaling $Y$ by a nonzero scalar preserves the stabilizer.
The proof identifies $S$ with the matrix centralizer in the group.

For the ambient modulus, the Gram matrix $J$ satisfies $J^tJ=1$ and
preserves the defining form. Conjugation by $J^{-1}$ normalizes the group,
including the determinant condition for the odd orthogonal group. Since
$u$ is diagonal, $uJu=J$. Thus this automorphism takes $u$ to $u^{-1}$.
It intertwines $\alpha$ and $\alpha^{-1}$, so their Haar moduli agree.
The moduli are positive and reciprocal, hence equal to one.

For $S$, `splitCentralizerExp` supplies an injective homomorphism $E$ from
the additive Lie centralizer, given by the finite exponential. The uniform
nilpotence bound gives continuity. Its range, the elements with diagonal
entries one, is open because the only other possible diagonal entry is
$-1$. Applying the open mapping theorem to the homomorphism onto this
range makes $E$ an open embedding. The Lie centralizer is a finite-dimensional
vector space over a local field and therefore locally compact and
$\sigma$-compact. The range is an open subgroup of a locally compact
Hausdorff group.

Pulling Haar measure on $S$ back along $E$ gives additive Haar measure.
The finite exponential commutes with conjugation. Thus pulling back by the
linear conjugation $e$ on the Lie centralizer multiplies this measure by
the Haar modulus of $\alpha|_S$. By `map_linearEquiv_addHaar` applied to
$e^{-1}$, this factor equals $|\det e|_F$. The determinant from
`splitDilation` is $t^{2n^2}$, giving the ratio $|t|_F^{2n^2}$ of the
stabilizer and ambient moduli.

## Integration on the quotient

`locallyCompact_points` uses the closed form and determinant conditions
inside the general linear group. The stabilizer is closed by its matrix
equations. The second countability of these spaces supplies regularity of
the given Haar measures. By `IsCompatible.map_quotientAutomorphism`, the
map $Sg\mapsto S\alpha(g)$ pushes the quotient measure forward to the
above ratio times itself. Composing with right translation by $u$ preserves
the same factor and gives $Sg\mapsto Sug$. At this new point the orbit
map takes the value $t^{-2}g^{-1}Yg$. Changing variables in the quotient
integral yields the asserted formula.
