# The pinned pullback in types B and C

In the change of Levi of AGIKMS §1.7 the argument of the representation
is conjugated by the inverse representative. For a symplectic or odd
special orthogonal group over either archimedean field, this module
computes the argument for `bcTitsLift` from `ArchimedeanTits` in the
charts `bcLeviEquiv` of `ArchimedeanLeviFactors`. It explains the signed
permutation of GL factors in §2.5 at the level of actual matrices.

For cuts $c,d$ of the same rank, let $a$ be a signed permutation
corresponding to a block map $B$ from $c$ to $d$. Write $e_c,e_d$ for
the two charts and $u$ for `bcTits` of $a$. The theorem
`ClassicalTits.BC.ArchChart.conjugates` proves

$$
 u\,e_c(x,y)\,u^{-1} = e_d(B.\mathrm{act}(x),y),
$$

where the residual rank is identified using equality of the last cuts.
The block action uses the identity field involution and the pinned
inverse transpose on flipped blocks. The theorem holds on the full Levi.

The calculation adapts the entry argument of `TitsSplitBCActionEntries`
to the archimedean group and its topological charts. `ArchChart.readLevi`
reads the matrix of `LeviBlocks.leviHom` using `Transporter.idx` to place
its entries in the order used for the Tits matrix. `bcTits_based` ensures
that the conjugate belongs to the second Levi. Write it in that chart by
surjectivity. In the resulting matrix intertwining equation, monomiality
compares entries at the two transported indices up to a ratio of column
signs. The sign formulas of `TitsSplitBCActionSigns` make this ratio one
on straight blocks. On reversed blocks the opposite submatrix reads the
inverse transpose, with reversal and alternating signs giving the pinned
formula. The middle indices are fixed with equal column signs, so the
middle submatrix is unchanged.

`bcTits_pullsBack` reverses the conjugation to give `PinnedBlocks.PullsBack`
for `WeylLift.leviConjugation`, using `cast_rankPullback` on the residual
coordinate. `bcTits_exists_pullsBack` obtains a suitable block map for
any relative signed permutation by `BC.Transport.exists_blockMap`.
These identities apply to the same full pullback whose restriction and
split action are computed by `WeylLift.actFull_zero` and
`WeylLift.actFull_split` in `ArchimedeanFlagReturn`.
