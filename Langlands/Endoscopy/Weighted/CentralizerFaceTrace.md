# Rational action counts on a Levi face

Let $N$ index a Levi face, $Q$ specify its roots, and $\eta$ be a truncation
parameter. `FaceOrbits` specializes `LiftedOrbits` to the lattice
$\Lambda=\operatorname{faceLattice}(e,N)$ and to the orthogonal projection of
$\eta$ used in `faceHitTrace`. It requires an orbit table and a projection
from the labelled hits with $q^n$ lifts over each compact coset for the given
twist. The lattice is discrete by `faceVector_hasLatticeBasis` for an
invariant frame.

Assume that $c\operatorname{covol}(\Lambda)$ is the common centralizer
factor and $q^{r+n}d=1$ for the common half-density $d$. Then
`FaceOrbits.count` computes the groupoid cardinality at twist $l$ as

$$
\sum_\psi \psi(l)\,\operatorname{faceHitTrace}(\psi).
$$

Indeed `hitTrace_count` evaluates this sum as the hit mass and
`LiftedOrbits.count` identifies the latter with the cardinality. Conversely,
if coefficients $f(\psi)$ give the same counts for all twists,
`faceHitTrace_of_orbits` applies `trace_of_lifted_orbits` with the stated
lattice and projection to obtain equality of each coefficient with $f(\psi)$.
Both assertions are finite counting identities conditional on the orbit and
normalization data. They require no general position assumption on $\eta$.
