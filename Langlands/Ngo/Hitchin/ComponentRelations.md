# Relations on cocharacters

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.10.3
(p. 72) describes two component groups by their duals. The restrictions in
§5.5.2 and Lemma 5.5.3 (pp. 98–99) depend on how these duals change when
both subgroups grow. This module states the algebraic step in passing from
the dual description to relations on the original lattice.

Let $M$ be the cocharacter lattice with an action of $G$. For a pair
$P=(I,W)$ of subgroups of $G$, `neutralRelations` is the kernel of the
canonical map $M\to M_W$. The points of the dual torus over $K$ are
characters $\kappa:M\to K^\times$. With a subgroup $W_0(\kappa)$ specified
for each character, `componentDualPoints` selects precisely the characters
fixed by $W$ for which $I\subseteq W_0(\kappa)$. In the application
$G$ includes the outer action and $W_0(\kappa)$ is the Weyl group of the
identity component of the centralizer of $\kappa$. The inclusion argument
uses only the subgroups, and works for any such assignment. In this
generality the definition gives a set of characters.

`componentRelations` is the simultaneous kernel of these characters.
`ComponentRelationsStatement` gives the following conclusions over an
algebraically closed field $K$ of characteristic zero, as for the dual
torus over $\overline{\mathbb Q}_\ell$.

* For a homomorphism $q:M\to C$ into an abelian group, the simultaneous
  kernel of the characters pulled back from $C$ is exactly $\ker q$.
  One way to see this is to separate each nonzero element by a character
  of its cyclic subgroup, then extend the character by divisibility of
  $K^\times$.
* Increasing either subgroup of $P$ shrinks the set of allowed characters.
  The same holds for the set of all monodromy-fixed characters.
* The two relation subgroups therefore increase. The simultaneous kernel
  of the monodromy-fixed characters is `neutralRelations`, since they are
  exactly the characters of $M_W$ pulled back to $M$. In particular the
  neutral relations are contained in the full relations.

Thus when the dual of a component quotient is identified with the indicated
characters via the cocharacter map, the relations recover its kernel.
The direction of the inclusions gives quotient maps from smaller pairs to
larger ones, and from the neutral model to the full model, all induced by
the identity on $M$.
