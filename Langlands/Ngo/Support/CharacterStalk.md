# A common character summand for the fibre actions

Ngô, *Le lemme fondamental pour les algèbres de Lie*, p. 114, passes to a character before applying the support argument. On p. 132 he uses freeness of projective modules over an exterior algebra and points out the product alternative to §7.5 for Hitchin fibres. `CharacterStalkStatement` records the compatibility needed to use a free action on the full fibre in the character argument.

Let $A$ be the unshifted geometric complex. The maps $\phi(g)$ on $A$ induce actions of the finite commutative group $\Gamma$ on each perverse cohomology object and on $\mathcal H^{2d}A$. They need not multiply as a group on $A$. For a character $\kappa$ the conclusion gives one retract $B$ of $A$ with `CharacterRealization` in those degrees and the following `FreeCharacterStalks` property.

Fix any point and a finite-dimensional space $V$. Suppose the total ordinary stalk of $A$ is finite-dimensional and free over $\bigwedge V$, with the specified scalar restriction. Assume the degree-one operators commute with the maps induced by $\phi(g)$, and for a nontrivial character also with the derived coefficient maps for $\kappa(g)$. Then the total stalk of $B$ admits a compatible finite-dimensional free action over the same exterior algebra, with both retract maps equivariant. The point and action are quantified after the choice of retract.

This assertion concerns the full ordinary stalk. To apply it via a product of fibres one still needs the comparison and compatibility of the generators. Passing from stalks to the rows of perverse support summands is the distinct filtration step of §§7.6–7.7.
