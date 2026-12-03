# Cuspidality of metaplectic tensors of quasicuspidal blocks

Let \(F\) be a nonarchimedean local field and \(n\) a natural number
with \((n : F) \ne 0\). The construction uses central \(\mu_n(F)\)-covers
with local splitting data and a supplied block-to-Levi cocycle comparison.
`kpRefinedBlockPowerInclusion` places the lifted radical of a refined
block in the preimage of the subgroup of matrices with \(n\)-th-power
determinant, since its projection has determinant one. The ordinary
block diagonal embedding carries the projected radical into the flattened
unipotent subgroup. The \(n\)-th power map on the block radical is
bijective because \(n\) is nonzero in \(F\). Lift an \(n\)-th root through
the block comparison and through the flattened splitting. The lifts have
the same projection and therefore have equal \(n\)-th powers, since the
kernel is central and killed by \(n\). This carries the lifted block
radical into the lifted relative radical.

`kpMetaplecticTensor_quasicuspidal` takes an
`IsGenuineMetaplecticTensorProduct` witness and quasicuspidality of each
genuine smooth block factor. The witness supplies an irreducible genuine
smooth Levi representation with the prescribed ambient central character,
and a nonzero intertwiner from the determinant-power tensor into its
restriction to the determinant-power subgroup. This criterion comes from
the transfer construction and its summand description in Kaplan, Lapid
and Zou, §4.2 and Proposition 3.10(3). The theorem shows that the relative
radical coinvariants vanish at every proper standard refinement.

A proper refinement is proper in at least one block. For any Levi
translate of the image of the supplied intertwiner,
compose with the relative coinvariant quotient. On a simple tensor
with just the refined block variable, the resulting linear map is
invariant under the block radical after precomposition by a block
lift of the translating element's inverse. This uses the conjugation
and individual-block action comparisons in `CoveredLeviIndividualBlock`.
The map therefore factors through zero by quasicuspidality of the block.
Simple tensors span, so the quotient kills every translate of the image.
The vectors whose full Levi orbits the quotient kills form a
subrepresentation containing a nonzero vector, and irreducibility makes
it the entire Levi representation.
