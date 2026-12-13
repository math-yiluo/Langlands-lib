# Projection onto a central character in the trace comparison

Flicker and Kazhdan, *Metaplectic correspondence* (1986), pp. 53–54,
§§18 and 20, work with a fixed central character. A comparison in which
several central characters occur can recover this convention if the
comparison holds on all central translates. This module gives a sufficient
criterion for that procedure in the product identity used in §28.

## Uniqueness of the coefficient

`HasKPCentralTraceExpansion L χ a` means that the characters $χ_i$ are
unitary and that for every central translation $z$ one has a summable
expansion

$$ L(z)=\sum_i χ_i(z) a_i. $$

The index set may be infinite and the same character may occur more than
once. `HasKPCentralTraceExpansion.zero_coefficient` treats $L=0$. Divide the
expansion by the prescribed unitary character $Ω(z)$. Translating by $w$
now multiplies the $i$-th summand by $χ_i(w)/Ω(w)$. The averaging argument
`kpTraceCharacterProjection` restricts to indices for which these ratios are
one for all $w$. Evaluating at the identity gives $\sum_{χ_i=Ω}a_i=0$.

For `HasKPCentralTraceExpansion.coefficient_eq`, subtract two expansions of
the same function, indexing the difference by the disjoint sum. Restricting
to the character $Ω$ and splitting the resulting sum proves equality of the
two total coefficients at $Ω$.

## Product traces

`HasKPCentralAction.unitary_unique` uses a nonzero vector in a discrete
subspace. Preservation of its norm forces the character values to have norm
one, and equality of two scalar actions on that vector forces equality of
the characters.

`HasKPFixedCentreProductTrace.of_expansions` assumes a family of genuine
discrete subspaces with central actions and irreducible admissible local
components. For each tuple of tests the covered trace, expanded over this
family with the product of the local traces as coefficients, must agree on
all central translates with a source expansion. Its source coefficient at
$Ω$ must equal the product of the specified target traces. Other source
coefficients are unrestricted subject to the expansion hypotheses.

The coefficient lemma gives the normalized identity on exactly the summands
where the centre acts by $Ω$. The given span condition on the whole family
descends by `HasKPCentralAction.le_closedSpan_sector`. The additional local
conditions on summands need only hold after the restriction. The argument
does not supply the translated comparison, the normalization of its source
coefficient, or the initial span condition.
