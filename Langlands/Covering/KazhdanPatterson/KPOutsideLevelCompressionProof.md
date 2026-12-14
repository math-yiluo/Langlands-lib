# Compressing restricted product translations

`kpOutsideLevelCompression` proves `KPOutsideLevelCompressionStatement`. Write $S$ for the image of the selected places, $W(S)$ for the space fixed by `kpOutsideLevel K S` and $M_i$ for the vectors fixed by $K_i$ acting in the single coordinate $i$.

## Nonvanishing

If $M_i\ne0$, every nonzero vector has a translate by $G_i$ whose orthogonal projection to $M_i$ is nonzero. Indeed, the common kernel of the projections after all these translates is closed. It is invariant under the auxiliary group, whose operators commute with the local action and preserve the local fixed space in both directions. It is also invariant under the restricted product. To see this, write a restricted family as a single coordinate times a family trivial there. The latter commutes with the local action and with the projection, and the former simply changes the translating element. Joint irreducibility forces the kernel to be zero since a nonzero vector in $M_i$ lies outside it.

Apply this observation to a nonzero vector of $W(S\cup\{i\})$. The single translation and the projection both preserve the other level conditions. The projected vector also satisfies the condition at $i$, and splitting off that coordinate shows it lies in $W(S)$. Starting with the supplied exceptional set enlarged by $S$, finite induction removes all extra exceptions. Thus $W(S)$ is nonzero.

## Compression

The orthogonal projection $P$ to $W(S)$ commutes with the auxiliary action and selected translations since they and their inverses preserve $W(S)$. For a family $x$ trivial on $S$, induct on a finite set outside which it lies in the distinguished subgroups. The base case acts identically on $W(S)$. Split off a single unselected coordinate $i$ and call the remaining family $y$. For $u,w\in W(S)$, move $π(y)$ to the other side of the inner product as $π(y^{-1})$. Both $u$ and $π(y^{-1})w$ now lie in $M_i$, since $y_i=1$. The hypothesis on the local compression extracts a scalar. The induction hypothesis deals with $y$.

Finally `split_list` writes an arbitrary family as the ordered product of its selected single coordinates times a family trivial on $S$. Commuting $P$ past the first product and applying the preceding calculation to the last factor gives the formula.
