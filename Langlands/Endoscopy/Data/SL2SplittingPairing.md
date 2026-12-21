# The sign of the two cohomological factors in elliptic SL₂ transfer

Let $E/F$ be a quadratic extension of a nonarchimedean local field of
characteristic zero and $H$ its norm-one torus. Fix a separable closure
$K$ of $F$ and an embedding of $E$ into $K$. For $x,y\in H^1(F,H)$,
`classSign` is $+1$ if $x=y$ and $-1$ otherwise.

## Detection of equality

`quadraticKappa_pairing_div` proves
\[
 \langle x/y,\kappa\rangle=\operatorname{classSign}(x,y)
\]
for the quadratic sign $\kappa$. Indeed, let $\chi$ be the character
corresponding to $\kappa$ under local duality. Every complex character of
$H^1(F,H)$ comes from a component of the Galois-fixed dual torus, hence from
a fixed point. By `quadraticKappa_cases` the only possibilities are the
trivial character and $\chi$. Characters separate points of a finite
abelian group, so $\chi$ is injective. Its values equal their inverses by
`quadraticKappa_pairing_inv`, hence have square one. They must be $-1$
away from the identity.

## Application to the factors

Take the SL₂ dual datum of Kaletha, *Lectures on the Stable Trace Formula
with Emphasis on SL₂*, Examples 3.14 and 3.37. As in `SL2CorootRestriction`,
fix a maximal torus $T$, a simply connected cover of the derived group,
and an $F$-isomorphism $i:T\to H$. Let $p:T_{\rm sc}\to H$ be the composite
of the covering map on tori and $i$.

`quadratic_isDeltaIValue_iff` expresses $\Delta_I$ by pairing the image of
a splitting class under $p_*$ with $\kappa$.
`quadratic_isDeltaI_mul_isDeltaIIIOne_iff` characterizes the possible
products $\Delta_I\Delta_{III_1}$ as
\[
 \operatorname{classSign}(p_*x,p_*y),
\]
where $x$ satisfies `IsSplittingClass` and $y$ satisfies `IsInvariantClass`.
This follows by applying `isDeltaI_mul_isDeltaIIIOne_iff` to the transported
embedding, moving the quotient class to $H$ by naturality and evaluating
as above. The quotient order follows Langlands–Shelstad, *On the definition
of transfer factors*, §§3.2 and 3.4. The formula retains both existence
conditions and assumes the torus identification. It makes no assertion
that these two terms alone give the full transfer factor.
