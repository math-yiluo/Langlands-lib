# Descent to a rational position of the subgroup

Let $C$ be a chart normalized by word vectors and realizing transport $t$. Suppose a tame geometric conjugator $g$ gives a chart $A=C.\mathrm{rechart}(g)$ realizing $s$. The latter restricts to a chart of a subgroup $M$ via $i$, with torus containing a maximal split torus of $M$. Assume the Waldspurger prime bound for an upper bound on character rank.

`FacetPositionDescentStatement` concerns a position $v$ admissible at depth $r$ for $t$ and a rational move $n$ in the ambient group. Suppose a geometric element $a$ of the subgroup makes the following equivalence hold for every geometric Lie vector $X$ and rational depth $d$.

$$
 \operatorname{Ad}(i(a)n)X\in\mathfrak g_{A,v,d}
 \quad\Longleftrightarrow\quad X\in\mathfrak g_{C,v,d}.
$$

Then there is a **rational** element $m$ of $M$ and an $s$-admissible $w$ at the same depth $r$ such that $i(m)n$ takes $v$ in $C$ to $w$ in $A$ in the sense of `Chart.CarriesTo`. This conclusion includes the rational character displacements. The hypothesis on $a$ only concerns Lie bounds.

This is the position descent implicit in the use of centralizer representatives in Waldspurger, *Endoscopie et changement de caractéristique* (preprint), §5.2, pp. 49–50, and *Endoscopie et changement de caractéristique. Intégrales orbitales pondérées*, §6.9, pp. 1805–1806, before (13). The geometric hypothesis puts the translated position in the image of the subgroup building up to ambient central directions. Rationality allows descent into the apartment of a maximal split torus after subgroup translation. The formulation lets the position vary in the changed chart so those central directions can be set by the character displacements. Recording admissibility allows the resulting position to be used for a grade test.
