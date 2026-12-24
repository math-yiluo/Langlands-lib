# Recognition of fixed grades by refined coefficients

This internal reduction for the component calculation of AGIKMS Appendix B,
especially Proposition B.3.2(2a), combines `ComponentStableCell` and
`ComponentOrbitInduction`.

`Presented` identifies a piece with smooth induction from a subgroup $R$
of the connected group, carrying its outside operator to the action on
functions given by conjugation of the argument by the outside involution
and a coefficient operator $T$. The equivalence can be changed by an
intertwining equivalence of coefficients that also preserves the operators.
`Presented.change` proves this by pointwise evaluation.

In the notation of `StableCell`, take $R\le P$ to be the preimage of the
Levi stabilizer under $p:P\to M$. The representation `refined` pulls the
Haar-corrected coefficient back to $R$. For the outside operator $B$ on the
inducing representation assume $B\sigma(\theta(q))=\sigma(q)B$. Given a
presentation using another coefficient $\tau$, `presented_of_coefficient`
only requires an $R$-equivalence $b$ from `refined` to $\tau$ satisfying
$b([B\sigma(y)v])=T(b([v]))$ for every $v$. Surjectivity of the quotient
map extends this test to the whole coefficient.

Suppose the connected group is Hausdorff, the Levi modulo its orbit
stabilizer is compact, and compact subsets of the radical lie in compact
subgroups. `matches_of_presented` uses `StableCell.comparison` at the
identity and then `matches_of_direct` to identify the induced grade with
the presented piece. The inverse of $\theta$ equals conjugation by the
outside involution. For the ordered orbit with representative $w$,
`orbitMatch` chooses the two correction elements $y,1$. This gives the
local input to `filteredTerms_of_orbitMatches` for that orbit.
