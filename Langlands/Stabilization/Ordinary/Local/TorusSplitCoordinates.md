# Split coordinates for the topology of torus points

`TorusSplitCoordinatesStatement` relates evaluation of cocharacter
tensors to the regular-function topology on affine points. It is an
auxiliary comparison for the local topologies in the proof of Arthur,
*A stable trace formula III*, §8, Lemma 8.1, pp. 118–124.

Let $T$ be an affine commutative group scheme over a field $F$ that
becomes a split torus over $E/F$. There is a finite index set $I$ and
an integral linear identification $d:X_*(T_E)\simeq\mathbb Z^I$ such
that for every field $L$ in a tower $F\subset E\subset L$, equipped
with a topology making it a topological ring, there is a group
isomorphism and homeomorphism
$$
c:T(L)\longrightarrow (L^\times)^I.
$$
Use the affine point topology on the left and the product of the unit
topologies on the right. For $x\in L^\times$ and $\nu\in X_*(T_E)$,
the $i$th coordinate of `towerEvaluation` on $x\otimes\nu$ is
$x^{d(\nu)_i}$. This uses the same $d$ for every such $L$.

The comparison comes from choosing a splitting over $E$, then using
base change on coefficient points and the coordinates of the finite
product of multiplicative groups. The powers describe the compositions
of a cocharacter with the coordinate projections. This statement concerns
points over extensions of $E$. Descent to a local ground field is a
separate step.
