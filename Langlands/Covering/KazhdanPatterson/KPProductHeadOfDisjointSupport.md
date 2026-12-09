# Irreducible heads of two-factor products with disjoint support

`KPDisjointPairProductHeadFor` concerns two irreducible factors for the
parameter-`c` Kazhdan–Patterson family. Given the products in both orders at the
same central character and disjoint weak cuspidal supports, any irreducible
quotient of the specified product is its irreducible head.

`kpDisjointPairProductHeadFor` proves this property for the Hilbert pairing or
its inverse under the Jacquet induction support criterion
`KPJacquetInductionSupportCriterionFor`.

The proof uses Kaplan, Lapid, and Zou, Proposition 5.2(3), to realize the
specified product as opposite induction from a tensor product for the swapped
order. The disjoint-support Jacquet criterion gives multiplicity one for that
tensor in the standard Jacquet module of the opposite induction. The
opposite-induction cosocle theorem gives uniqueness up to isomorphism and
multiplicity one of the irreducible quotient. These properties give the
uniqueness of the quotient kernel in `Classification.IsIrreducibleHead`.
[Kaplan, Lapid, and Zou](https://doi.org/10.1090/ert/659)
