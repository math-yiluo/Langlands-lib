# Normalizing a relative transfer factor

`Langlands.Endoscopy.SimultaneousTransfer.bifactorNormalization` proves
[`BifactorNormalizationStatement`](Bifactor.md#normalization). Fix a base
point $x$ in the matching locus $D$ and a value $c\in\mathbb C^\times$.
Write $R(y)=\Delta_{II}(y)$ for the root product and
$P(y,z)=\Delta_{\mathrm{imp}}(y,z)$ for the inverse pairing. The relative
factor is $B(y,z)=R(y)R(z)^{-1}P(y,z)$.

The ratio convention and formula for $B$ come from Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, I.2.1 p. 28 and
I.2.2 pp. 32–33 (`moeglin-waldspurger-2016-twisted-stabilization-1`,
PDF SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
The criterion concerns the supplied data in `Bifactor`. It leaves the
verification of transitivity for particular pairings to the application.

In the commutative group $\mathbb C^\times$, the two occurrences of
$R(z)$ cancel to give

$$
B(y,z)B(z,w)=R(y)R(w)^{-1}P(y,z)P(z,w).
$$

Cancelling the common root ratio in the comparison with $B(y,w)$ shows
that $B$ is transitive exactly when $P$ is transitive (`Bifactor.Transitive`).

Suppose this holds. Put $\Delta(y)=B(y,x)c$. Transitivity gives
$B(y,z)\Delta(z)=B(y,x)c=\Delta(y)$, which is the ratio condition
`Bifactor.IsFactor`. Also $B(x,x)^2=B(x,x)$, so $B(x,x)=1$ and
$\Delta(x)=c$. For any other such factor, taking $z=x$ in its ratio
condition forces the same value $B(y,x)c$ at every $y$.

Conversely, the existence of a factor already suffices. Substitution gives

$$
B(y,z)B(z,w)
=\Delta(y)\Delta(z)^{-1}\Delta(z)\Delta(w)^{-1}
=B(y,w).
$$

The first cancellation argument now gives transitivity of $P$.
