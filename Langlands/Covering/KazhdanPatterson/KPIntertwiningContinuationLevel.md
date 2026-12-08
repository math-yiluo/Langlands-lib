# Finite level of continued Kazhdan–Patterson intertwiners

`HasUniformFiniteLevel p M D` is the family version of `HasFiniteLevel p f` from
`Langlands.Covering.GenuineAutomorphicForms`. One identity neighbourhood in the
cover gives right invariance of all the functions `M ν`, `ν ∈ D`, under its
members whose images have trivial archimedean component.

For an intertwining continuation `M` of a section `f`,
`IsKPIntertwiningContinuation.eq_borelFlatIntertwiningInCompactPicture` cancels
the nonzero Iwasawa height character in the defining agreement with the
integral on a sufficiently regular chamber. For an element over the standard
compact subgroup that fixes `f` on the right, compact-picture covariance gives
equality of the scalar evaluations at `g` and `g * k` there. The scalar
meromorphic identity theorem, in the form
`eqOn_borelFlatIntertwiningContinuation_comp_right_of_mem_standardCompact`,
extends that equality to `D` when all evaluations have holomorphy domain `D`.

If `p` is continuous, `eventually_mem_standardCompact` places all elements with
trivial archimedean projection in the standard compact subgroup on an identity
neighbourhood. Intersecting it with the neighbourhood from `HasFiniteLevel p f`
gives `IsKPIntertwiningContinuation.hasUniformFiniteLevel` for the whole family
on `D`. Specializing to one parameter gives
`IsKPIntertwiningContinuation.hasFiniteLevel`.
