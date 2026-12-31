# Rational roots of Jordan masses

The scalar terms can be indexed by the same ordered rational diagonals
as the split orbital terms. For $n>0$ and a scalar $a\in K^\times$,
`scalarRootPairs` is the set of pairs $t$ with $t^n=(a,a)$. If $a$
has a root, the pairs are obtained by multiplying that root independently
by two $n$th roots of unity. Thus there are $n^2$ pairs when $K$ contains
a primitive $n$th root of unity. Equal entries are allowed.

`scalarRootTerm` assigns $f(t_0^n)$ to a pair with coinciding powers
and zero otherwise. For $f$ vanishing on powers outside a finite set $B$,
`scalarRootTerm_hasSum` sums this function to $n^2$ times the sum of
$f$ on the powers in $B$. The proof sums over the disjoint finite sets
of ordered roots and verifies vanishing off their union.

To check the support condition for Jordan tests, `denseRange_idele_val`
proves density of the idèles for the additive adèle topology. Independent
principal approximations in the infinite and finite factors give a dense
set of pairs. At such a pair replace every zero factor by the corresponding
factor of an idèle approaching zero, using the closure result from
`AdelicRadicalCharacterProof`. Every resulting pair is a unit.

Continuity thus reduces vanishing to tests on idèles. There the ordinary
Jordan test is evaluation on a conjugate of the rational Jordan element.
For an anti-genuine cover test at a power scalar the idèle twist equals
one and the lift is good. Nonzero evaluation would place the scalar in
the respective finite Jordan index set. Applying the counting formula
to any functional sending the zero test to zero gives
`ordinaryJordanRoot_hasSum` in degree one and `coverJordanRoot_hasSum`
in degree $n$. Only global powers occur in the latter sum.
