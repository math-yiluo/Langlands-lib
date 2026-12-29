# Induction at a fixed central character

In *A stable trace formula III. Proof of the main theorems*, §3, pp. 28–29,
34 and 38–39, Arthur tests cuspidality by induction from proper Levis.
The arguments carry the given central character. Here the geometric
arguments with this character are the images of geometric distributions
on compact tests modulo the centre, as in `LocalSourceCharacter`.

Fix a Levi inclusion and compatible ordinary or stable evaluation rows
`InductionRows` as in `LocalSourceInducedPairing`. Assume compatibility
of the central translations with these rows, and `Inclusion` for the
two centres with surjective lift. `Inclusion.section_below` pulls back
an ambient section along `leviHeight`. Surjectivity ensures that this
preimage meets every lower height orbit. `HeightSection.exists_subset`
chooses one height in each intersection, with the choice depending only
on the orbit. This argument allows the preimage to contain more than
one height in the same orbit.

For a compact test modulo the ambient centre, take its `sectionClass`
and then the compact constant term. On the lower section the common
regular values are the prescribed ambient evaluations. They transform
by the inverse lower character because the lift preserves characters.
`Inclusion.constant_compact` applies `realize_compact` to give a lower
compact test modulo the centre with those values everywhere on the
common regular set.

`InductionRows.form_induce` compares the pairings for any two almost
compact tests with this regular agreement. On a single lower parameter
fibre the induced distribution is supported on the image fibre by
`transpose_supported_image` for the supplied continuous
`ParameterInclusion`. Only the corresponding ambient height contributes.
Local constancy of height and continuity of parameter inclusion give
agreement of these two slices near the lower parameter on common regular
points. Thus `fibre_ext` gives equality on the entire singular fibre.
`value_eq` extends the equality to finite parameter support. Its linear
functional is an extension of the induced pairing from the lower
geometric subspace, used only on that subspace.

Consequently an argument annihilating lower compact central tests induces
one annihilating ambient compact central tests. `InductionRows.induceCharacter`
descends the dual constant term through these kernels. It commutes with
projection and retains the pairing formula on almost compact classes.
`cuspidal_iff_inducedCharacter` tests the source cuspidal subspace precisely
by the induced projected arguments, using surjectivity onto the projection
images in `cuspidal_iff_induced`. The criterion concerns the specified
family of Levis. Testing all proper inductions requires a covering family.
