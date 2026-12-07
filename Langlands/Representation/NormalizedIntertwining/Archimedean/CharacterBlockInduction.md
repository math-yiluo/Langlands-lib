# Induction of character blocks

When every compact-finite function of a block is a multiple of a character,
the scalar transformation law in each block determines a compact Levi
slice by its value at the identity of the Levi. The proof applies
`leviSliceFactor_mem_KFinite` to each partial evaluation and multiplies
the character factors. The Iwasawa decomposition then gives scalar Levi
covariance at every group element, since the Levi normalizes the unipotent
radical.

Conversely, if the character function lies in each block space, the
product character is a generator of `leviProduct`. Right derivatives
preserve the unipotent and scalar Levi transformation laws. The iterated
right derivatives therefore have slices in `leviProduct`, giving
membership in `inducedKFinite` for smooth compact-finite functions that
are left invariant under the unipotent radical and have scalar Levi
covariance (`HasCharacterCovariance` requires both laws).
If the compact-finite block space is nonzero, a nonzero vector in it
has nonzero evaluation at the identity by the character formula.
Rescaling this vector gives the character function. The two
directions of scalar covariance then compare the induced function
spaces whenever the source blocks have the given character formulas
and the target block spaces contain those characters.

This is the function model of normalized parabolic induction in
`Langlands.Representation.NormalizedIntertwining.Archimedean.Basic`
specialized to character inducing data.
