# The norm boundary on geometric points

Let $E/F$ be any finite extension of fields of characteristic zero and
$K$ a separable closure of $F$. Set $\Gamma=\operatorname{Gal}(K/F)$,
$W=\operatorname{Res}_{E/F}\mathbb G_m$ and $T=\ker(N:W\to\mathbb G_m)$.
The schemes used here are `WeilGm.groupScheme` and
`WeilGm.normOneCommGroupScheme`. The abbreviation `NormOneH1 F E K`
is `TorusH1 F K T` from [Splitting](Splitting.md), with locally constant
left cocycles of $\Gamma$ in the group of $K$-points of $T$.

`Langlands.Endoscopy.LocalDuality.NormBoundaryStatement` asks for a unique
multiplicative equivalence

$$
 F^\times/N_{E/F}(E^\times) \longrightarrow H^1(F,T)
$$

with the following graph. For $t\in F^\times$ and $c\in H^1(F,T)$,
the image of the coset of $t$ is $c$ exactly when `IsNormBoundary F E K t c`
holds. This means that there are $w\in W(K)$ and a locally constant
cocycle $z$ representing $c$ such that

$$
 N(w)=t,\qquad \iota(z_\sigma)=w^{-1}\sigma(w)\quad(\sigma\in\Gamma).
$$

Here $t$ on the right is mapped into $K^\times$, the norm on $W(K)$ is
`tensorNormUnits` in the coordinates of `WeilGm.affineUnitsEquiv` on
$(E\otimes_F K)^\times$, and $\iota$ is the actual kernel inclusion on
points. No embedding of $E$ in $K$ or choice of lift is part of the input.

## Origin and scope

T. Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*,
Fact 3.3 and Example 3.4, printed p. 61 (`singapore-endoscopy-beyond-2024`,
PDF p. 74, SHA-256
`4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`),
uses the connecting map for the determinant on the quadratic torus.
The finite-extension form here is derived from the same norm sequence.
Over $K$ the norm becomes the product in embedding coordinates, so admits
lifts of all units. The cohomological input for surjectivity of the
connecting map is the vanishing of $H^1(F,W)$ by Shapiro and Hilbert 90.
The explicit graph fixes the cocycle direction even when the quotient has
exponent greater than two. The module gives a statement only.
