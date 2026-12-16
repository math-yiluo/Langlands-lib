# Polynomial and invariant algebras under transport of root data

These constructions implement transport for the split quotient in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §§1.1 and 1.10, printed
pp. 8–9 and 20. They are defined over any commutative ring $k$.
For an isomorphism of root data $e:P\to Q$, the character map $X\to X'$
induces `Langlands.Ngo.toralAlgebraEquiv k e` between the corresponding
symmetric algebras over $k$. On integral linear forms it sends $\ell_x$ to
$\ell_{e(x)}$. Applying `toralAlgHom_ext` to these generators proves the
inverse laws and, using `toralWeylEquiv_smul`, intertwines the action of $w$
with the action of its conjugate by $e$.

Surjectivity of the Weyl group isomorphism now shows that the forward map
takes invariants to invariants. Injectivity of the algebra equivalence shows
the same for the inverse, giving `toralInvariantsEquiv k e`. Applying the
contravariant spectrum functor for $k$-algebras gives `toralSpaceIso k e`
from the toral space of $Q$ to that of $P$, and `toralBaseIso k e` in the same
direction on the quotients, both over $\operatorname{Spec} k$. The algebra
constructions allow independent universes for the lattices. For the schemes
both character lattices lie in the universe of $k$.
