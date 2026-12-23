# Restricting induction at exponent zero

`InitialCutStatement` gives a way to use a full induction operator on a
packet table bounded by degree. It is an auxiliary result for the
exponent-zero calculation in AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, Lemma 7.2.2(2), printed
pp. 122–124, and its use in §7.3. The degree restriction belongs to the
formalization of the table. The motivating operation adds two copies of
a block of length one, raising the parameter degree by twice the dimension
of its Weil representation.

`InitialCut.Data` supplies a linear map $A$ on the free $\mathbb N$-module
on irreducible labels, a predicate selecting families, a degree, an upper
bound and an increment. Each constituent on a selected input stays in
the selection and raises degree by the specified increment. The operator
`retained` agrees with $A$ on each selected basis vector whose next degree
fits. It vanishes on every other basis vector. The label space stays the
same throughout.

The statement has three parts.

1. `Laws` asserts equality of the two $k$-th powers on each selected
   basis vector whose degree plus $k$ increments fits. Commutation of
   $A$ with the Aubert permutation passes to the restricted operator
   when the permutation preserves the degree and the selection.
2. `Full X b D` gives comparisons on a selected family in the degree
   bound. The one-pair restriction law and multiplicity bound apply
   only where the next degree fits. The derivative identity, vanishing
   without a pair, and removal of a pair use the full operators. These
   data suffice for `InitialBounded.Unitary` with the prescribed full
   induction and its restriction.
3. For a table, `Line` requires that a length-one occurrence of the class
   selects the input and that `Full` holds on the family of each selected
   occurrence. On a discrete input missing the class, the new-pair packet
   comparison for $A$ is needed only for selected inputs whose target fits.
   These assumptions give `InitialBranch.Line` for the retained operators.

The statement does not assert a derivative identity for the truncated
operator or construct the full packet comparisons.
