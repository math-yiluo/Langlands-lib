# The Picard action on the section locus

Let \(J\) be a commutative flat affine group locally of finite presentation
on the disc and \(G\) affine. Suppose \(V\) is separated over the disc,
\(\theta:J\to G\) fixes the reference section on every test (`Fixes`)
and the action at the frame extends to a commuting action on every
torsor with a Springer section (`Extends`). Given existence of twists,
`picardAction` and `regularAction` give actions on the fibre and on its
regular part over each coefficient algebra. These are the two loci in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.3, with the
stabilizer and extension properties made explicit as hypotheses.

`Sections.fixed` checks invariance of the equivariant section by evaluating
at the frame and applying rigidity with the flat group \(J\) as parameter.
`Sections.twist` descends the section to the quotient torsor and checks
the frame value. Pulling the resulting section back along the quotient
map gives the original one on the second factor. The quotient map is
surjective, so any set containing the image of the original section
contains the image of the descended one. This proves stability for
`locus U` with arbitrary \(U\).
