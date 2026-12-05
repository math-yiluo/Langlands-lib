# Definite coordinates of the Harris unitary group

The group of the Harris matrix involution has one distinguished index `d`.
The construction applies for every `n : ℕ`. For `n ≥ 1` the distinguished
factor is `U(n − 1, 1)` with maximal compact `K₁ = U(n − 1) × U(1)`. It is
noncompact for `n ≥ 2`. The other factors are `U(n)`. At `n = 0` all groups
are trivial.

The definition `harrisCompactCoordinates` is a continuous group equivalence
from `harrisFactorComplement n d` to the product of
`(ClozelRealPlace.compactInvolution n).unitary` over the indices `i ≠ d`.
It evaluates each matrix tuple in the complement at those indices and views
each matrix as a tuple indexed by `Unit`. The real involution at every such
index is the definite signature involution, so the unitary equation holds
in the corresponding one-factor group.

The inverse assembles the given units coordinatewise and inserts the identity
at `d`. The unitary equations hold separately at each coordinate. The entry
at `d` places the result in the kernel of the distinguished projection.
Evaluation and insertion are inverse by the coordinate descriptions, and
evaluation preserves multiplication. Continuity of each map follows from
continuity of the matrix and inverse-matrix coordinates. The theorem
`harrisCompactCoordinates_matrix` identifies the evaluated matrix with the
original entry in the tuple.

This coordinate equivalence combines the description of the Harris involution
as a product in `Langlands.Shimura.Unitary.Domain` with the kernel definition
in `Langlands.Shimura.Unitary.HarrisUnitaryCoefficientFactor`. It gives the
compact-place coordinates for the archimedean product test of Clozel's
Proposition 4.11, equations (4.17) and (4.20).
