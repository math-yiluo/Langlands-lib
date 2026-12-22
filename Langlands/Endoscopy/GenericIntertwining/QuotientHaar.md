# Normalizing the measure on the Weyl quotient

For the quotient integral of AGIKMS v3 §1.2 and the reduction in §§2.1–2.3, let $a$ be a lift with target radical $N$ and kernel $H$. Write $p:N\to H\backslash N$ for the projection. `RationalWeyl.QuotientMass` asks for right invariance and the single value
\[
  \nu(p(N\cap K))=\mu(\mathcal O)^{d},\qquad d=\texttt{inversionDimension}\ a.
\]
Here $K$ is the specified compact open level and $\mu$ is a fixed additive Haar measure. The power is one for the empty set of entries, with no restriction on the conductor.

`Lift.measure_eq_of_mass` gives uniqueness whenever compact subsets of $N$ lie in compact subgroups. Translates of the finite open test give local finiteness. The closed kernel inherits the compact containment property, so its Haar measure is bi-invariant. Invariant quotient measure uniqueness then gives proportionality, and equality on the finite positive test fixes the constant.

On the rational points with the indicated torus positions, `EntryChart.quotient_mass` uses level factorization to identify the inverse image of the patch in the complementary subgroup with its integral level. `LevelHaar` computes that level's mass. `EntryChart.quotient_eq` applies uniqueness, using compactness and openness of the ring of integers to check finiteness and positivity. `CompactModel.IntegralLift.integrates_iff_realizes` combines this equality with the complementary subgroup formula and scalar change of variables. This identifies the two integral predicates for the very same intertwining map. Convergence and the mass of any independently chosen analytic measure remain inputs.
