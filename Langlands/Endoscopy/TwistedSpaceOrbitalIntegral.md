# Orbital integrals in a left chart

`Langlands.Endoscopy.TwistedSpace.orbitalIntegral_chart` proves
[`OrbitalIntegralStatement`](TwistedSpaceStatement.md) directly from the
commuting actions of a [twisted space](TwistedSpace.md) and the Library's
[transport theorem for compatible measures](../Analysis/Local/QuotientMeasureEquiv.md).

## Conjugation and the two quotient spaces

Fix an origin $δ$, write $c(a)=aδ$ and let $θ$ be `continuousAd` at $δ$.
By definition $θ(x)$ is the inverse image of $δx$ under $c$. Thus
$δx=θ(x)δ$, and commutation of the actions gives
$$
 x^{-1}c(a)x=(x^{-1}a)(δx)=c(x^{-1}aθ(x)).
$$
Injectivity of $c$ makes the condition that the left side equal $c(a)$
equivalent to $x^{-1}aθ(x)=a$. This proves equality of the full point
centralizer $H$ and the twisted centralizer $K$ as subgroups of $G$.

For any two equal subgroups, substituting one for the other gives the
identity topological group isomorphism on the subgroup and the identity
homeomorphism on its left quotient. Applying this construction to $H=K$
gives maps $i$ and $j$ with $i(z)=z$ in $G$ and $j(Hx)=Kx$.
For $f:X\to\mathbb C$, write $F$ for the intrinsic orbit function at $c(a)$
and $T$ for the twisted orbit function of $f\circ c$ at $a$. Evaluating at
a representative and applying the displayed formula gives
$F(Hx)=T(Kx)$. Quotient induction therefore gives $F=T\circ j$ everywhere.

## Measures and change of variables

Let $μ,m,ν$ be compatible measures on $G,H,H\backslash G$ respectively,
with $m$ right invariant. The proof uses `isMulRightInvariant_map` for
$i_*m$ and applies `QuotientIntegration.isCompatible_map_equiv` to the
identity on $G$ together with $i$ and $j$. The representative formulas
above are precisely the required commutation conditions. Since pushing
$μ$ forward by the identity leaves it unchanged, the resulting compatible
triple is $μ,i_*m,j_*ν$.

With the Borel structures on the quotients, $j$ is a measurable equivalence.
After substituting $F=T\circ j$, `integrable_map_equiv` and `integral_map_equiv`
give
$$
 F\in L^1(ν)\iff T\in L^1(j_*ν),\qquad
 \int F\,dν=\int T\,d(j_*ν).
$$
Here membership in $L^1$ denotes `Integrable` for the indicated function.
The second equality uses total Bochner integrals, so it holds even when
both functions fail to be integrable. The comparison requires no measure on
$X$ and introduces no scale factor.
