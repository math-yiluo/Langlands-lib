# The elliptic SL₂ sign on the preimage torus

Let $E/F$ be quadratic in characteristic zero, $K$ a separable closure,
$\tau:E\to K$ a chosen embedding and $W$ a topological group with a dense
continuous homomorphism into $\mathrm{Gal}(K/F)$. Let $H$ be the norm-one
torus of $E/F$. The starting point is `SL2EllipticTorus.quadraticDualTorus`,
whose endoscopic element gives `quadraticKappa` on $H$. The matrix datum
comes from the elliptic example in Kaletha, *Lectures on the Stable Trace
Formula with Emphasis on SL₂*, Examples 3.14 and 3.37.

Fix `a : AlgebraicFundamentalGroup.Choice F G` and an $F$-isomorphism
$i:T\to H$ out of its chosen maximal torus. The argument works for any
such choice. In particular the use of the SL₂ dual datum does not impose
an identification of $G$ with SL₂. Admissibility of $i$ and existence of
matching elements or conjugators are outside the assertion.

## The character

`quadraticMatchedTorus` transports the dual embedding along $i$. Its point
$s_T$ is the pullback of the quadratic sign. The Weil action and triviality
on central elements follow from the corresponding facts on $H$ by
`DualTorusEmbedding.ofIso_realizes` and `ofIso_killsCenter`.
`quadraticScRestriction` is therefore defined by `fixedScRestriction`.
Writing $p:T_{\rm sc}\to T$ for the covering map on tori, the value at
$y\in X_*(T_{\rm sc})$ is
\[
 (-1)^{\operatorname{quadraticCoordinate}_\tau((i\circ p)_* y)}.
\]
Indeed, `quadraticScRestriction_pullback` composes the two dual maps and
`quadraticScRestriction_apply` evaluates the resulting character.

## The local pairing

Over a nonarchimedean local field, `quadraticScRestriction_pairing`
identifies the pairing of a class $c$ on $T_{\rm sc}$ with that of
$(i\circ p)_*c$ on $H$ against `quadraticKappa`. `torusCupDescent` gives
equality of the values whenever both pairings are realized. Existence
from torus duality gives each direction of the equivalence.

The two fixed points of the dual of $H$ are the identity and the quadratic
sign. Since inversion preserves the nonidentity point, its associated
character on $H^1(F,H)$ equals its inverse by multiplicativity of local
duality. Thus `quadratic_isDeltaIIIOneValue_iff` expresses the quasi-split
$\Delta_{III_1}$ of Langlands–Shelstad, *On the definition of transfer
factors*, §3.4, as the pairing on $H$ of the pushed-forward invariant class.
The inverse in their definition has no effect here. This identity concerns
that single factor and leaves the evaluation on specific norm boundaries
separate.
