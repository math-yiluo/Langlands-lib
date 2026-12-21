# Bounding a sequence by split torus translation

`BoundedTranslationStatement` concerns the action of a diagonalizable group
with free character lattice $M$ on an affine scheme with coordinate algebra
$A$. Assume that the grading by $M$ is strong. For every degree $m$, this
means that $1$ is a finite sum of products of elements of degrees $m$ and
$-m$. Translation by a closed diagonalizable subgroup of an affine group
has this property by `CharacterAction.isStrong_ofTranslation`.

Let $L$ be a field with valuation ring $O$ and let
$O^{\mathbb N}\subseteq B\subseteq L^{\mathbb N}$ be a subring. Call a
sequence bounded if it belongs to $B$. Fix a natural number $n$ and assume
that raising to the $n$th power is surjective on
$(L^{\mathbb N})^\times/B^\times$. If an $L^{\mathbb N}$-point has bounded
values on degree-zero elements, there is a character
$t:M\to (L^{\mathbb N})^\times$ such that the translate by $t^n$ has
bounded values on every element of $A$.

This is an auxiliary algebraic criterion for bounding representatives of
orbits as in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.4.
It comes from choosing a divisor for a finite family in each valuation
ring and using a dual family of homogeneous elements. The power condition
allows for subsequent averaging over a splitting field.
