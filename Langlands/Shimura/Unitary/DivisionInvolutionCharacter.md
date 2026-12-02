# Character comparison of local division transfers

`nonempty_equiv_division_comp_of_matches` compares two local
Jacquet–Langlands pairs across topological group equivalences of the split
and division groups. It assumes that corresponding elements go to
corresponding elements and that the split representations agree under
pullback. It proves that the division representations agree under pullback.
The centre of the group to which the representations are pulled back has
characteristic zero.

Every regular division unit has a matching split element. At this pair
`isJacquetLanglandsPair_iff_trace` gives the split character value as the
division trace times the sign `(-1)^(n-1)`. Pullback by the split group
equivalence preserves the character value at the corresponding point.
The split representation equivalence and uniqueness of character values
then give equal signed traces. Cancelling the sign gives equal traces
on all regular division units. The proof uses
`irreducibleDivisionUnitsFiniteDimensional` and
`coeff_eq_zero_of_traceSum_isRegular` to conclude equivalence of the two
division representations.

The argument uses the defining local character identity in Badulescu
(2008), §2.3. Source `badulescu-2008-global-jl`,
SHA-256 `bbfe20d3ae2c8f119898236a90bb6c9563b1662965844b153e2a71e72bb52b9d`,
file `0704.2920.tex`, lines 485–503. [Badulescu (2008)](https://arxiv.org/abs/0704.2920)
