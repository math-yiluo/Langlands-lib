# The endoscopic root datum on the common lattices

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.8, pp. 17–18 (`ngo-2010-fundamental-lemma-published`, SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`), takes the identity component of the centralizer of a point $\kappa$ of the complex dual torus. Its positive roots come from the chosen positive system in the dual group. Dualizing this prescription motivates the following construction in `Langlands.Ngo`.

Let $D$ be a finite reduced based root datum on the paired lattices $X,Y$. A complex point of the dual torus is a homomorphism $\kappa:Y\to\mathbb C^\times$, written `Multiplicative D.Y →* ℂˣ`. The dual root indexed by $i$ is $\alpha_i^\vee$ in $Y$. Thus `KappaRoot D κ` selects the indices with $\kappa(\alpha_i^\vee)=1$. No order condition on $\kappa$ enters the construction.

`kappaRootDatum D κ` keeps the pairing on $X,Y$ and restricts both embeddings to the selected indices. The simple calculation
$$s_i(\alpha_j^\vee)=\alpha_j^\vee-\langle\alpha_i,\alpha_j^\vee\rangle\alpha_i^\vee$$
shows that reflection in a selected root preserves the selected indices. Applying $\kappa$ gives a quotient of powers of $1$. The restricted permutation is its own inverse, and the reflection identities and reducedness follow from those of the original datum. The root, coroot and reflection permutation projection lemmas record the inclusions explicitly.

`kappaDatum D κ b` equips this root datum with a base $b$. `IsKappaBase D κ b` requires that a selected root be positive for $b$ exactly when it was positive for the ambient base, and likewise for coroots with the two flipped bases. The condition restricts all positive roots, since a simple root of the subsystem can be nonsimple in the original datum. `KappaBaseStatement` asserts existence and uniqueness of such a base for every $D,\kappa$. The comparison with the connected centralizer as an algebraic group requires a separate argument.
