# Euler characteristic of compact multiplicities

The relative Lie algebra complex has an integer Euler characteristic when
its cochain spaces are finite dimensional and the complex is truncated at a
degree $n$ with $C^{n+1}=0$. This module adapts the rank calculation of
`RelativeCohomologyEuler` to the relative Lie algebra complex without an
additional group equivariance condition.

`relativeDifferential` uses preservation of relative cochains and the
square-zero identity to map $C^i$ into $Z^{i+1}$. Its range is $B^{i+1}$,
and its kernel identifies with $Z^i$. Rank-nullity and the quotient
dimension formula give

$$\dim C^i=\dim H^i+\dim B^i+\dim B^{i+1}.$$

For `relativeEuler`, subtract the signed cochain dimensions from the signed
cohomology dimensions and telescope the resulting differences of signed
boundary dimensions. The two endpoint boundary spaces vanish. If the Lie
algebra is finite dimensional, every alternating map of degree greater than
its dimension vanishes by linear dependence, providing one choice of cutoff.

For a finite-dimensional compact pair module $E$ in the representative
function construction, take the coefficients to be $\operatorname{Hom}(E,V)$.
`finite_compactIntertwiners` transfers finite dimensionality from the cochain
space in degree $q$ to compact intertwiners into the corresponding Zuckerman
module via `compactIntertwinerEquiv`. If cohomology through $n$ vanishes
outside degree $q\le n$, `signed_multiplicity_eq_euler` identifies the
alternating sum of cochain dimensions with $(-1)^q$ times the dimension of
these intertwiners. The vanishing and finiteness hypotheses are explicit.
