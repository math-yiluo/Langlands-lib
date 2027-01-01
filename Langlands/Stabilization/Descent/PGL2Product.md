# A positive product with the same scalar and regular values

`PGL2ProductStatement` uses the witnesses of `PGL2GermStatement` over the real
numbers and the $p$-adic numbers for $p$ in a finite set $S$ containing two.
It is the special product calculation for the local normalization of
Mœglin–Waldspurger, vol. 1, I.2.4 (p. 34), and the two operations in vol. 2,
VII.1.11 (pp. 770–772) and VII.3.2 (pp. 788–789).

`Measures` requires scalar Haar measure and an actual compatible Weil quotient
measure on $E_v^\times\backslash\mathrm{GL}_2(\mathbb Q_v)$, where
$E_v=\mathbb Q_v[M]$. It includes positivity on open sets and finiteness on
compact sets. The product assertion includes existence of these measures.
The commutant is closed and abelian, the matrix group is unimodular and the
quotient is by the full commutant of $M$ upstairs. In the projective coordinates
of `PGL2Germ` this is the neutral quotient. The same scalar Haar is used to
average the lift and in the scalar integral. The assertion allows all choices
of the indicated Haar measures. It does not prescribe a global Tamagawa volume.

`tests` chooses the lift, its scalar average and the local function of the
regular parameter together. `orbital` is the product of genuine integrals of
these averages along the orbit of $[M]$. `unfolded` uses the iterated scalar
and orbital integrals of those very lifts, before any division by a rational
stabilizer. The equality of the products and strict positivity are the local
Fubini and positivity conclusions at zero, using $A_0=M$.

`regular` multiplies the discriminant-normalized factors along the product of
local charts. Only its germ at zero matters. The square roots of the
discriminants at the involution give
$$|2|_\infty\prod_{p\in S}|2|_p=2\cdot\tfrac12=1.$$
The limit and the value at zero are both `orbital`. Thus restriction to any
filter of regular points tending to zero gives the same limit. In particular
there is no unaccounted archimedean factor of two. The real factor is taken
on the split component.
