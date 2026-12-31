# Auxiliary rows with independent choices of normalized factors

Arthur, *A stable trace formula I*, §4, (4.1)–(4.4), normalizes the
product of absolute factors. In a change of auxiliary data as in §6,
pp. 82–83, the local pullback uses a character of the finer target.
This module compares two sets of absolute factors given normalizations
for the original and transported product formulas respectively.

`Normalization.rebase` allows any other base point. The cocycle rewrites
the local comparison, and the unramified identity holds on every pair.
Apply `factorAt_eq` to the finite ramified set and to the new base
point. The product formula for the two base points cancels the original
pairing and gives the required ramified identity.

`finer` and `coarser` are maps on matching orbits between a finer row
and its projection. Both keep the source point, using the image
equivalence under the auxiliary map with common source levels.

Write $u_v(x)$ for the pullback multiplier and $b$ for the finer base
point. Rebase the coarser normalization at the projection of $b$.
`adjustment` uses the units $u_v(b_v)$. Their global product is one by
hypothesis, and `finite_multiplier` turns that product into a limit.
The pairings agree and the canonical factors change by $u_v$ by the
definition of `pullFormula`. Hence `Reference.correction` gives the
required correction product over the given admissible $V$.

`along_finer` cancels $u_v(b_v)$ in the relative factor formula, leaving
the test multiplier $u_v(x)$. `along_coarser` applies the inverse
comparison. `factorAt_pull` proves
\[
 \prod_{v\in V}\Delta'_v(x_v)=
 \left(\prod_{v\in V}u_v(x_v)\right)\prod_{v\in V}\Delta_v(\pi x_v).
\]
It expands each product at its base point and cancels the correction
against the ratio of the two base products. The family of matching pairs
is indexed by all places with no restrictedness condition.

The projection assumes strong regularity. The weighted pullback and
the finer transfer data give integrality outside finite sets. For the
cocenter character, `finprod_baseWeight` gives the base product
hypothesis. There is no local equality of the absolute factors required
between the two systems. The finer normalization for the specified
transported formula is essential.
