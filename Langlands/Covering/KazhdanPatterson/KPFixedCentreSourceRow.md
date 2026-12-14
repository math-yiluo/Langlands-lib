# Multiplicity one for the source row

In the product trace argument of Flicker–Kazhdan, *Metaplectic correspondence* (1986), §28, pp. 105–106, the auxiliary tests at two places select certain summands. These lemmas separate what can be deduced from that one choice of auxiliary tests from the question of which other summands can occur.

`HasKPSourceRow` is a normalized product trace identity on a finite set of free places. The spectral coefficient is the indicator of a predicate $R$ on the index set, and the target has coefficient one. The identity includes convergence for every product of test functions. Under irreducibility of all the local models, `HasKPSourceRow.single` gives exactly one index satisfying $R$ and identifies its local models with the targets up to equivalence. The proof restricts the sum to the subtype specified by $R$, cancels the unit coefficients there and applies product trace multiplicity one.

`IsKPDiscreteFamily.eq_of_single` deals with a spanning orthogonal family of discrete subspaces with a property $B$. Suppose a condition on subspaces is preserved by unitary equivalence and only a specified member of the family can satisfy it. Any discrete subspace satisfying both $B$ and this condition equals that member. Indeed a nonzero inner product with another member would give an intertwining isometry onto that other member and transport the condition. Subtract the projection onto the specified member. The remainder is orthogonal to the entire family and belongs to its closed span, so it vanishes. Irreducibility turns the resulting inclusion into equality.

These conclusions leave open whether there are summands outside the selection. The identity itself is a hypothesis.
