# Weak approximation for units of finite-dimensional algebras

Let $F$ be a number field, $S$ a finite set of finite places and $A$ a finite-dimensional associative unital $F$-algebra. No commutativity or simplicity is required. `InnerBlock.LocalUnits S A` is the product
$$
\prod_{v\mid\infty}(F_v\otimes_F A)^\times
\times \prod_{v\in S}(F_v\otimes_F A)^\times .
$$
Each scalar extension has its finite-dimensional module topology over $F_v$. Its units have the units topology, which records an element and its inverse. The map `InnerBlock.diagonal S A` sends a unit $a$ to the family of $1\otimes a$.

`InnerBlockApproximationStatement` asserts that this map has dense range. It also states the consequence that a complex function continuous on an open set in the product vanishes throughout the set if it vanishes at the images of all rational units in the set.

This is the approximation argument for the equal-field case of Arthur, *A stable trace formula III. Proof of the main theorems*, §8, Lemma 8.2, p. 126, with the setting and condition (8.8) on p. 125. In that case there are no complementary places at which boundedness must be imposed. In a block realization of a Levi subgroup of an inner form of $\mathrm{GL}_n$, take $A$ to be the product of the matrix algebras of the blocks over the division algebra. The algebra statement allows any open set, including the regular locus when expressed in these coordinates. It does not classify inner forms or their Levi subgroups.

The generalization to arbitrary $A$ uses the openness of invertibility and ordinary weak approximation in the coordinates of an $F$-basis. Invertibility descends from a single completion by finite dimensionality.
