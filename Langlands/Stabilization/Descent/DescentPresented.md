# Vanishing and evaluation for the presented parameter classes

`DescentPresentedStatement` connects the vanishing proposition and the corollary of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VII.7.1(3)–7.2, pp. 872–873, by the three character equations of VII.7.9, pp. 899–900. It works with the datum component from one torus diagram in VII.6.4, pp. 838–844.

## The two sets of classes

`Classes M` is the quotient of the presented global data by torus equivalence. Write $J$ for this quotient. Its injection $p$ into the parameter group, its fibre description and `Edges.Tests` are precisely the properties from `DescentCharacterFibreStatement`. The subgroup $P_0$ is the simultaneous kernel of the first and second maps subject to the inertia image conditions. For each $j\in J$ the statement gives an equivalence $e:P_0\to J$ such that $p(e(t))=t p(j)$. This assertion requires no finiteness.

The finite set $D$ indexes the rational representatives of VII.7.1. The common test quotient and `DescentAuxiliary` determine the weighted summands $a(W,d,u)$ at each auxiliary level. Put

$$\Phi(W)=\sum_{d\in D}|U[W,d]|^{-1}\sum_{u\in U[W,d]}a(W,d,u).$$

The label $W$ runs over finite sets of places. Each level supplied must satisfy the `DescentAuxiliary` conditions, including generation by density. One may index the applicable levels by adjoining a fixed sufficiently large set to every $W$. Existence of geometric data at those levels is a separate input.

## Nonzero average

For inhabited $D$, `Inputs` combines the following hypotheses.

* Take the identification of the rational classes with the finite group of VII.7.5, the exact diagram for the three maps of VII.7.6–7.7 and the hypotheses for openness in `DescentReduction`.
* Use the character agreement on the distinguished subgroup, the openness condition, and the comparisons of weighted transfers of VII.7.4 and VII.7.8. The latter are needed on equality of the two characters on the whole group.
* Supply the duality isomorphism of VII.6.5(1), p. 844, the pairings on the fixed group and central quotient, the single-place compatibilities and the inertia test of pp. 845–847. The two prescribed characters have the values attached to the given edges. These inputs concern the same three maps as the exact diagram.

The conclusion for every supplied level is that $\Phi(W)\ne0$ forces equality of the characters on the reference group and produces an element of $J$. Thus $J=\varnothing$ forces $\Phi(W)=0$. The argument does not require a base rational class when $D$ is empty.

## First average

For finite $J$ use the vanishing of $\sum_j\delta_j$ when $D$ is empty from VII.6.9. For inhabited $J$ the outside character identities and `DescentEvaluation.Comparison` must hold for all pairs at sufficiently large levels. The conclusion of VII.7.2 then takes the form

$$\left(\sum_{j\in J}\delta_j\right)\bar f[d_V]=\frac{|P_0|}{|D|}\Phi(W)$$

for all sufficiently large $W$. The empty rational case uses zero for the empty sum and for division by zero. The named reduction and evaluation statements and their local comparison premises are explicit. The identification of presented classes with the full triples in $J(H)$, the arithmetic dualities, the number-field realization of the comparison data and the Tamagawa calculation remain separate.
