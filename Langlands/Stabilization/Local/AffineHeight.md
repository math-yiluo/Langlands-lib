# Affine heights of a twisted Levi

The source is Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VIII.1.1, printed p. 935 (PDF p. 375), the paragraph
on the affine space preceding (1). The identifier is
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

## Coordinates

Let $M$ be the Levi and let $\delta\in\widetilde M(F)$ induce the
automorphism $\tau$ of $M$. The `TwistedSpace` $B$ has underlying set $X$
and acting group $M(F)$. The compatibility hypothesis in
`AffineHeightStatement` identifies $\operatorname{ad}_\delta$ on points
with $\tau(F)$. The statement applies to any group scheme with these data
over a characteristic-zero nonarchimedean local field. Reductivity and the
ambient group play no role in the coordinate identities.

`invariantCharacters` is the kernel of $\tau^*-1$ on the group of
rational characters. `HeightSpace` uses the real additive dual of this
kernel as coordinates on $\mathcal A_{\widetilde M}$. `leviHeight`
restricts `Langlands.Endoscopy.localHeight` to those characters, with
\[
 \exp\langle H_{\widetilde M}(m),\chi\rangle=|\chi(m)|_F,
 \qquad |\varpi|_F=q^{-1}.
\]
Here $q$ is the residue cardinality. The domain uses additive notation for
multiplication in $M(F)$. `heightKernel` and `heightLattice` are respectively
$M(F)^1=\ker H_{\widetilde M}$ and
$\mathcal A_{\widetilde M,F}=\operatorname{im}H_{\widetilde M}$.

`heightOrbits` gives the relation for the left quotient
$\widetilde{\mathcal A}_{\widetilde M,F}=M(F)^1\backslash X$.
`affineHeight` uses $\delta$ as origin and assigns $m\delta$ the coordinate
$H_{\widetilde M}(m)$ in the image subgroup. Extending translations to the
whole real space, the same coordinates represent the contracted product
$\widetilde{\mathcal A}_{\widetilde M,F}\times^{\mathcal A_{\widetilde M,F}}
\mathcal A_{\widetilde M}$ by sending $([x],v)$ to
$\widetilde H_\delta(x)+v$.

## Coordinate identities stated here

`AffineHeightStatement` states the exponential normalization and the
bijection from the orbit quotient to the image subgroup given by these
coordinates. Both actions of $m$ translate the coordinates by its height,
so conjugation fixes them. Changing origin to $\delta'$ subtracts
$\widetilde H_\delta(\delta')$. These are the coordinate form of the
principal homogeneous space assertion on p. 935 and its consequences by
restriction to invariant characters. The statement does not assert
discreteness or full rank of the image, or an identification with a
cocharacter model of the real space.
