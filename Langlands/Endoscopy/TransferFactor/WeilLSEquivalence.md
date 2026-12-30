# The Langlands–Shelstad multiplier

Langlands and Shelstad, *On the definition of transfer factors* (1987),
§1.2, pp. 5–6, use the product $Z(\widehat G) Z(\xi')^\circ$ in condition
(iii) for equivalence. `Weil.IsLSEquivalence D E x` gives the dual-side
conditions (ii) and (iii) in the [ordinary matrix model](../Data/Basic.md).
Write $\mathcal D,\mathcal E$ for the two images of extensions of $W$.
The element $x\in\widehat G$ must satisfy

$$
 (x,1)\mathcal D(x,1)^{-1}=\mathcal E,\qquad
 x s_D x^{-1}=z c s_E,\quad z\in Z(\widehat G),\quad
 c\in Z_{\widehat G}(\mathcal E)^\circ.
$$

Here $\xi$ and $\xi'$ are the inclusions. Conjugation by $(x^{-1},1)$
therefore gives the isomorphism $\beta$ from the target extension to the
source in (ii). `extensionCentralizerComponent E` takes the connected
component of one in the complex topology of the matrix group. Its
commutation condition uses every $(m,w)\in\mathcal E$, including the
Weil action, since $(c,1)$ commutes with $(m,w)$ precisely when $cm=mc$.
Taking $c=1$ recovers the multiplier condition of
`EndoscopicDatum.IsEquivalence`.

This predicate concerns only the dual side. On the group side, the
[transport on tori](WeilPointTransport.md) specifies the compatibility
of an $F$-isomorphism with the dual map for the chosen presentations.
