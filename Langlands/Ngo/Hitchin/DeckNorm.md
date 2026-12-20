# The norm in a split torus chart

`UnitRestriction.deckNorm` is the product of the translates of a torus
section over a finite group $G$. In a basis $b_i$ of the cocharacter
lattice and at a lift $l$ of a test scheme through the cover, the value on
$\chi$ is

$$
  \prod_{g\in G}\prod_i y_i(g^{-1}l)^{\langle\chi,\rho(g)b_i\rangle}.
$$

Here $y_i$ is the restricted unit in coordinate $i$, and $\rho$ denotes
the action on cocharacters. This formula implements the induced torus
construction used in Ngô, *Fibration de Hitchin et endoscopie*, Lemma 6.6,
pp. 30–32, in the coordinates needed for *Le lemme fondamental pour les
algèbres de Lie*, Proposition 4.10.3, pp. 72–73.

Additivity in the character and multiplicativity in each unit make this a
homomorphism to split torus points. `deckValue_restrict` pulls back each
factor using naturality of restriction of units and of the graph of the
translated lift. The product then gives `deckNorm_restrict`.

In `deckNorm_move`, replacing $l$ by $kl$ and reindexing by $g\mapsto kg$
leaves the argument of $y_i$ unchanged. The exponent becomes
$\langle\chi,\rho(k)\rho(g)b_i\rangle$, which gives the formula at $l$
with the character $\psi$ satisfying
$\langle\psi,n\rangle=\langle\chi,\rho(k)n\rangle$. Descending the
result to a specific group scheme requires a comparison with its charts.
