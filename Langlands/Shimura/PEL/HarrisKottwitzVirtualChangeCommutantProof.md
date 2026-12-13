# Local equivalence in the generated field

The theorem `harrisKottwitzVirtualChangeCommutant` proves
`HarrisKottwitzVirtualChangeCommutantStatement`. For a regular rational
similitude $g$ in the division algebra, its centralizer over $\mathbf Q$
is the underlying rational algebra of $K[g]$. Indeed, elements of the
adjoin commute with the generator, and the converse follows from
`Langlands.JacquetLanglands.exists_sum_pow_of_commute_regular_division`.

The proof composes this identification after tensoring with $F$ with
`Langlands.CentralSimple.baseChangeElementCentralizer`. The resulting
map to the ambient algebra is injective and acts on pure tensors by
inclusion on the right. Tensor induction therefore shows that it
intertwines the extended field conjugation and the ambient involution.
Both the given commuting unit and its inverse lie in the centralizer.
Transporting that unit back through the isomorphism gives a witness in
$F\otimes_{\mathbf Q}K[g]$. Applying the injective map reduces the
required equality to the original one with the same scalar.
