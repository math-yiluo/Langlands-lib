# Distinct characters in an oriented compact Weyl orbit

Let $C$ be a `Chamber` as in `ProductRealChamber`, with weights $m_j$.
For a signed permutation $w=(\sigma,b)$ the character `Chamber.monomial`
on the compact torus has exponent $(-1)^{b_j}m_j$ at $\sigma(j)$.
`monomial_apply` reindexes its product to match the expression in
`Chamber.expansion_mul`.

`Oriented` allows arbitrary support of the expansion coefficients in type C.
In type D it requires that the product of the inversion signs be constant
on the support. This permits either coset of the even signed permutations.
It is useful when applying the compact formula to one choice of orientation
of a standard parameter.

`monomial_eq` tests a putative equality of characters on one circle at a
time. By `zpow_separate` the signed exponents must agree. In
`orbit_injective`, their absolute values recover the permutation because
the half-weights are strictly increasing. Every nonzero weight also
recovers its inversion sign. There is at most one zero weight, and only
in type D. Cancelling the product of all remaining signs recovers this
last sign from the fixed parity. Without the support restriction the two
choices of that sign would yield identical characters.

`Chamber.independent` now applies Dedekind's linear independence of
characters to the support. If `expansion` vanished at every regular
point, clearing the common denominator by `Chamber.expansion_mul` would
make the sum with coefficients $c_w/\operatorname{orientation}(w)$ vanish
there. This sum is continuous on the full torus, so `dense_regular` makes
it vanish everywhere. Linear independence forces each coefficient to
vanish. `Chamber.nonvanishing` concludes that any oriented expansion
with at least one nonzero coefficient has a nonzero regular value.
