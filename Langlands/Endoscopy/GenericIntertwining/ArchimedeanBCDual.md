# The dual Levi in split types B and C

For the standard Levi of AGIKMS, *Local intertwining relations and
co-tempered A-packets of classical groups*, §1.7, the GL factors occur
once each in the product. In the standard representation of the dual
group, each GL matrix also contributes its inverse transpose on the
opposite coordinates, written in reverse order. The middle coordinates
carry the residual parameter. The module expresses this construction in
`ClassicalAdjoint.Parameter` for any topological source group in `Type`.

## The matrix embedding

`bcDualMatrix b c` applies `SplitBC.LeviBlocks.leviHom` for the **dual**
family. Its continuity and injectivity follow from the corresponding
properties of that homomorphism. `bcDualMatrix_dual` uses
`leviHom_mem_points_iff` to preserve the form and `det_leviHom` to
identify the determinant with the residual determinant. This last
identity works for both families, so the determinant-one condition in
`ClassicalAdjoint.group` follows even for a symplectic dual. In that
case `gram_odd_eq_sp` identifies the two alternating Gram matrices.

`bcDualMatrix_blocks` compares the coordinate labels of the dual family
with the restrictions of its standard weights to the original split
centre. A nonzero matrix entry forces equality of cut labels by
`leviHom_mem_leviSubgroup`. Each negative label is the key of a GL block.
On that interval the weight restricts to the same functional as the first
axis, by `GLBlocks.restrict_axis_eq`. The reflected interval has the
negative functional. A residual axis restricts to zero since a nonzero
central coordinate would put it inside a GL block by
`GLBlocks.inside_of_nonzero`. This includes the case of an empty set of
cuts. The middle weight of an odd dimensional dual is itself zero.

## Parameters and conjugation

Given continuous GL homomorphisms and a continuous residual homomorphism
into the dual group, `bcAssembly` applies the embedding pointwise. The
diagram action is trivial, so multiplicativity implies the cocycle law
for any auxiliary character. `bcAssembly_eq_iff` recovers each labelled
coordinate from the assembled value. `bcAssembly_bounded` takes the
product of the compact closures of the input ranges and maps it through
the continuous embedding. The image is compact and closed in GL and
contains the entire parameter range. `bcAssembly_conjugate` embeds the
individual conjugating matrices together, giving a single element of
the dual Levi valid on the whole source group. These results use the
input homomorphisms directly and do not require a classification of the
residual representations.
