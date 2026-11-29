# Nonzero quasicuspidal Jacquet descent in a product Levi

`Langlands.AllField.CuspidalSupport.localFieldMinimalRefinedJacquet` proves
[the published statement](LocalFieldMinimalRefinedJacquetStatement.md) for
every nonarchimedean local field, every rank, and every nonzero smooth
complex representation of the actual product Levi.

The whole refinement keeps each block intact. Its radical is trivial, so
the coinvariant relation span is zero and the quotient map is injective.
This supplies a nonzero quotient, including in rank zero. Every flattened
block has positive size, so its block count is bounded by the ambient rank.
The proof uses `Nat.findGreatest` to choose a refinement \(S\) with maximal
flattened block count among the refinements with nonzero quotient.

For a further refinement \(R\), the proof composes the two coinvariant
projections, using the normalized \(S\)-action transported by
`flattenedLeviEquiv` for the second projection. An element of the radical
of the composed refinement factors as an \(S\)-radical element times a
refined Levi element. The first factor disappears in the first quotient.
The Levi factor belongs to the radical of \(R\) in flattened coordinates.
The full \(S\)-modulus on that factor is a product of ones by
`LocalFieldData.leviModulus_refinedUnipotent`, so the inverse half-modulus
is also one. The second projection therefore kills the relation from the
Levi factor. The composite descends to the direct quotient and is
surjective since every iterated class lifts through both projections.

If \(R\) is proper, flattening \(R\) strictly increases the block count.
`BlockShape.flatten_composeRefinement` identifies that count with the
count for the composed refinement. A nonzero iterated quotient would
then make the directly composed quotient nonzero, contrary to the
choice of \(S\). This gives quasicuspidality in the flattened coordinates.

The descent is the argument in Bernstein–Zelevinsky, *Induced
representations of reductive \(p\)-adic groups I* (1977), §§2.3(c) and
2.14(1), printed pp. 446 and 449. The proof uses the surjective direction
of the quotient comparison needed for the nonvanishing implication.
Source ID `bernstein-zelevinsky-1977-induced-i`, SHA-256
`8424600228ab72c5937e45edceefcae410a2a0b8f5ebf282185691542aa89092`.
