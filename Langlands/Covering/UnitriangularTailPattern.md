# The final-column subgroups of the upper unitriangular group

For each cut `t`, `TailUpper R r t` is the group of upper unitriangular
matrices over a commutative ring whose strict entries vanish in columns
before `t`. It is normal in the upper unitriangular group. Multiplying
an upper unitriangular matrix on the right by a tail matrix leaves every
entry in the earlier columns unchanged. After multiplying on the right
by the original matrix's inverse, the earlier columns therefore agree
with the identity.

For a normal pattern subgroup over a second-countable commutative
topological ring with its Borel σ-algebra, conjugation by any upper
unitriangular element preserves the product of a σ-finite additive
invariant measure in the strict entries. If two entry arrays agree at
all smaller gaps, the difference between their current entries is
preserved by conjugation. This follows by applying the triangular
matrix multiplication law twice. The conjugation chart thus adds a
correction depending only on smaller gaps, and `finiteTriangularTranslation`
preserves the entry product measure.
