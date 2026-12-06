# Unit exponents on upper unitriangular matrices

For a commutative topological ring `R` and a natural exponent `e` whose image
in `R` is a unit, `upperUnipotentUnitPowerHomeomorph` sends each `n × n`
upper unitriangular matrix to its `e`-th power. It is a homeomorphism for the
subgroup topology inherited from `GL_n(R)`. If `R` is the ring of adeles
of a number field and `e > 0`, the diagonal map sends the scalar `e` and its
inverse in the field to mutually inverse adeles.

The proof extends the superdiagonal root argument of `UpperUnipotentPowers`.
The power equation for a matrix `1 + X` with strictly upper triangular `X` has linear term
`e • X`. The error beyond this term, in each superdiagonal entry, depends
only on the entries in lower superdiagonals. Iterating the resulting correction
with the inverse of `e` produces the unique root after at most `n` steps.
Taking powers is continuous by matrix multiplication. The inverse uses a finite
iteration of continuous matrix operations followed by `upperUnipotentOfStrict`,
which sends the determinant-one matrix `1 + X` into `GL_n(R)` by the continuous
inclusion of the special linear group.
