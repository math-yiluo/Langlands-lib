# The scalar centres on the two sides of local Jacquet–Langlands

The module `Langlands.JacquetLanglands.ScalarCenters` identifies the centres of `GL_n(F)` and of
`Dˣ` with `Fˣ` as topological groups, so that one Haar measure on `Fˣ` induces Haar measures on
both centres.

## The split side

`splitScalarCenter hn : Fˣ ≃ₜ* Subgroup.center (GeneralLinear n F)`, for `0 < n` and a field
`F` whose topology makes it a topological ring, sends `a` to the scalar matrix `a · 1`
(`splitScalarCenter_val`). It is injective because `n > 0`, and surjective because the centre of
`GL_n(F)` consists of the scalar matrices (`Matrix.GeneralLinearGroup.center_eq_range_scalar`,
Mathlib). The forward map is continuous (`GeneralLinear.scalarContinuous`). The inverse reads
the diagonal entry in position `(0, 0)`, which is continuous; reading the same entry on the
inverse matrix gives continuity of the inverse map into the topology of units.

## The division side

`divisionScalarCenter F D : Fˣ ≃ₜ* Subgroup.center Dˣ`, for `F` as above and a central
`F`-algebra `D` that is a division ring with its module topology and is a topological ring, sends `a` to the unit
`algebraMap F D a` (`divisionScalarCenter_val`). Every nonzero element of `D` is a unit, so a
central unit commutes with every element of `D` and lies in the centre of the algebra, which is
`F` by `Algebra.IsCentral`. The inverse map is the restriction of an `F`-linear left inverse of
`algebraMap F D`, continuous for the module topology; applying it to the inverse unit gives
continuity into the topology of units.
