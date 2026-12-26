# Numerical bounds for the matching diagram

Waldspurger, *L’endoscopie tordue n’est pas si tordue, intégrales
orbitales*, §4.3 (3), manuscript p. 48, uses a bound involving both
dimension and the orders detected by the torus rank. For the compact
argument of *A propos du lemme fondamental pondéré tordu*, §§5.1–5.4,
pp. 147–152, `GeometricTarget.compact` uses `WaldspurgerGroupBound` for
the Levi and the endoscopic group. This module compares those two
hypotheses with the bound of the ambient twisted Levi model.

For `D : DiagramReference F` write $M$ for `D.G` and $H$ for `D.H`.
`D.DimensionBound` asks only for
$$
  e_F\dim_F\mathfrak h+1<p,
$$
with a positive natural number $e_F$ having the prescribed valuation
of the residue characteristic. The Lie dimension is taken at the
identity. This definition separates the dimension term from the tests
on all positive $m$ with $\varphi(m)$ at most the absolute rank.

## Ranks

Over the separable closure both reference tori are split. The map
`D.ξ` is surjective on points there by `D.quotient`. Transport this
surjectivity through splitting isomorphisms and use injectivity on
characters of split tori to see that the rank of the endoscopic
torus is at most that of the Levi torus. `overClosure` transports a
splitting to the algebraic closure by transitivity of base change.
By maximality of the endoscopic reference torus, every geometric
closed split subtorus of $H$ has at most its rank. `rank_comparison`
combines these two inequalities and supplies a splitting of the
Levi reference torus with the resulting number of factors.

## Prime inequalities

`levi_bound` applies passage to a closed subgroup to the actual Levi
inclusion in `TwistedLeviModel`. For `endoscopic_bound`, use the bound
for $M$ on its split geometric reference torus. The rank comparison
covers every required totient test for $H$. Equality of the two
valuations identifies the ramification indices, so `DimensionBound`
supplies the remaining inequality with exactly the same index.
Conversely, testing the bound of $H$ on its own geometric reference
torus gives the dimension inequality. This proves
`endoscopic_bound_iff` under the bound for $M$.

Finally `bounds_of_dimension_le` derives both bounds from the given
ambient model whenever the endoscopic Lie dimension is at most the
ambient Lie dimension. The proof tests the ambient bound on the
composite inclusion of the split Levi torus. No comparison of the
Lie dimensions is built into the reference torus quotient hypothesis.
