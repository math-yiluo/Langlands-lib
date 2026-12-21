# Proof of covariance and evaluation of the auxiliary sum

`auxiliarySumProperties` proves the two parts of `AuxiliarySumStatement`
for the sum in Mœglin–Waldspurger X.3.5 (1), vol. 2, p. 1164.

## Representatives and auxiliary data

`auxiliarySum_classOf` evaluates the sum of linear maps on the class of a
test function. This suffices for equality on the orbital quotient by
surjectivity. In `auxiliarySum_conj` the translated and original lifts
have identical matching loci by `Factors.locus_eq`. The two transversals
can therefore be compared one rational conjugacy class at a time. If $g$
conjugates one source representative to the other, the extended factor
acquires $\chi(c)^{-1}\omega(g)$ by `Factors.law`, where $c$ is the central
translation. By `Source.index_normalized_conj` and `orbitalCharacter` the
index is unchanged and the normalized integral acquires $\omega(g)^{-1}$.
The source characters cancel. Taking $c=1$ and the same lift gives
independence of the transversal.

For a change of auxiliary data, `Transition.Normalization.locus` identifies
the two matching loci and `NormData.consistent_eq` gives literally the
same representatives. `Transition.Normalization.extended` multiplies each
summand by the transition weight. This weight is a unit, so it cancels in
the proportionality relation.

## Transfer and local constancy

`auxiliary_transfer` lifts a quotient class to a test function and applies
`LocalMatching.isTransfer`. Expanding the row by `Factors.row_apply` gives
precisely the sum times the square root of the absolute value of the twist
determinant, as in I.4.9 (4). The determinant is nonzero. On lifting the
transferred class to a test function, `DescentLaws.locallyConstant` gives
local constancy of its stable evaluation. Restriction to the matching rows
and division by that fixed square root prove `auxiliary_local`.

Finally, on the subspace where the evaluation at the constant term is
nonzero, the proposed proportionality factor equals the quotient of two
locally constant evaluations. Restricting the quotient to this subspace
gives the last assertion of `auxiliaryEvaluation`.
