# Character expansion of a lattice trace

Let $\rho$ be a representation of $\mathbb Z^r$ on a finite-dimensional complex
vector space. For $z\in(\mathbb C^\times)^r$, `kpLatticeMultiplicity` is
the dimension of the intersection of the generalized $z_i$-eigenspaces
of the coordinate operators $\rho(e_i)$. These are the multiplicities of
`kpLatticeExponents`, as proved in `count_kpLatticeExponents`.
The definition uses the coordinate convention of `tupleWeightCharacter`
so it can be applied to Jacquet modules with a uniformizer in each coordinate.

The commuting operators give independent simultaneous generalized eigenspaces
by the generalized eigenspace lemmas in `Mathlib.LinearAlgebra.Eigenspace.Pi`.
Finite dimension implies that only finitely many of the summands are nonzero.
The summands span since the scalar field is algebraically closed, and no
zero coordinate occurs since every coordinate operator is invertible.

On one summand the difference between $\rho(e_i)$ and the scalar $z_i$ is
nilpotent. Its product with any $\rho(w)$ is again nilpotent by commutativity.
This gives the trace recurrence $f(w+e_i)=z_i f(w)$. The translations
satisfying the corresponding character identity form a subgroup containing
all basis vectors. Thus on this summand the trace equals the character
times the dimension. Applying `BaseChange.Unitary.trace_eq_sum_fixed_of_mapsTo`
with the identity permutation gives `trace_eq_kpLatticeExponents`, the sum
of the characters with repetitions for every lattice element.
