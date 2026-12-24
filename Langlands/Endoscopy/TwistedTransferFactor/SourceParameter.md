# The dual cycle of the twisted source

`SourceParameterStatement` constructs the dual cycle of Kottwitz and Shelstad §5.1 from continuous Weil data satisfying (5.1.2). It identifies its pullback to the dual of the abelianization complex with the cycle of the central cocycle times the explicit boundary of the torus coordinate of $s$.

## Coordinates

Over a nonarchimedean local field $F$ of characteristic zero, use the tori $T_{\rm sc}\to T$ and the automorphism $\tau=\operatorname{Int}(p)\alpha$ of $T$ from the [source invariant](SourceInvariant.md). Write $L=X_*(T)$ and $L_{\rm sc}=X_*(T_{\rm sc})$ over $\bar F$. On $\widehat T=\operatorname{Hom}(L,\mathbb C^\times)$ take the contragredient Weil action through Galois. Write $r$ for restriction along $L_{\rm sc}\to L$. The map $j$ called `central` pulls characters of $\pi_1(G)$ back to $L$ by projection followed by comparison to the chosen presentation. The statement includes $rj(z)=1$ for all such characters.

Use image coordinates for $\widehat V$, where $V=(1-\tau)T$. Concretely `dualV` is the image in $\widehat T$ of $s\mapsto s/(s\circ\tau_*)$. This models the dual of $T\to V$ by inclusion and makes the map of complexes `pullback` dual to `project` in (5.1.4) take the form
$$
[\widehat V\xrightarrow{r|_{\widehat V}}\widehat T_{\rm sc}]
 \longrightarrow [\widehat T\xrightarrow{r}\widehat T_{\rm sc}]
$$
with identity in degree one. Here $\widehat T_{\rm sc}$ denotes characters on $L_{\rm sc}$, the adjoint coordinate. Regularity of a Weil cochain means continuity after evaluation at each lattice element.

## Cycle comparison

Let $a$ be a regular cocycle in characters of $\pi_1(G)$. Then $(ja,1)$ is a cycle on the right. Given $s\in\widehat T$ and a regular cochain $b$ in $\widehat V$ satisfying
$$
b(w)=s\,w(s)^{-1}\,j(a(w))^{-1}
$$
in image coordinates, $\kappa=(b^{-1},r(s))$ is a cycle on the left. Its pullback is exactly $(ja,1)\cdot\partial s$ in [the cycle model](../Principal/TorusComplex.md). This is the comparison used in the proof of Theorem 5.1.D(2). The assertion takes the cochain and its compatibility equation as input. Construction from the admissible embeddings and evaluation of the pairing are separate issues.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §5.1 pp. 54–57, equation (5.1.2), the definition of the dual class before Theorem 5.1.D and the dual of (5.1.4).
