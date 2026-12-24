# Detecting a double cover by a genuine character

`GenuineComparison` provides two general arguments for the proof of Kaletha, *Covers of reductive groups and functoriality*, arXiv:2209.14357v2, Proposition 2.8.1.

## Two covers of a common group

Let $X$ and $Y$ be extensions of $S$ by $\mu_2(\mathbb C)$ in topologically short exact sequences. Let $\chi$ and $\psi$ be genuine characters. Suppose $\chi(x)^2=\psi(y)^2$ whenever $x,y$ have the same projection. Then `GenuineCharacter.comparison` gives a topological group isomorphism preserving the kernel and projection and satisfying $\psi(e(x))=\chi(x)$.

Indeed, the ratio between the desired value and the value at an arbitrary lift has square one. Multiplying the lift by the corresponding kernel element gives existence. The projection and the value together determine a point because genuineness detects every kernel element. This gives the inverse and multiplicativity by uniqueness.

For continuity, `continuous_of_coordinates` removes the finite set of nonidentity signs from the unit group. Choose neighborhoods of two equal character values whose pointwise quotients avoid this set. Shrink any prescribed neighborhood of the desired lift by the character condition, then project it using openness. Nearby base points admit lifts in the shrunken neighborhood. A competing lift with character value in the other neighborhood must coincide with this lift, since their ratio is a kernel element. This proves continuity in both directions.

## The compatible tuples

For a family $e_i:G_i\simeq Y$ of topological group isomorphisms, set $f_{ij}=e_j^{-1}e_i$. Identity and composition follow by cancellation. After choosing an index $i$, `comparisonLimit` maps a compatible tuple to $e_i(x_i)$. It is independent of the index and has inverse $y\mapsto(e_j^{-1}(y))_j$. The subspace and product topologies give continuity in each direction.
