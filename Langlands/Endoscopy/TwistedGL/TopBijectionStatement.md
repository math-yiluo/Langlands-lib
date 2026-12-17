# Regularity and invertibility in the upper row

`TopBijectionStatement` states the analytic part of AGIKMS, Lemma 3.4.1(3),
p. 70, in the model of normalized induction on an ordered block decomposition.
The permutation acts from the reversed shape. Its input has blocks pulled
back by the pinned twist and parameter \(t_i=-s_{i^{\rm rev}}\). The field
automorphism is continuous and involutive, and the normalization uses one
unitary additive character and its self-dual Haar measure throughout.

Suppose the original blocks are irreducible, admissible and tempered. Require
\(\operatorname{Re}(s_{i^{\rm rev}})=\operatorname{Re}(s_{j^{\rm rev}})\)
whenever \(i<j\) and \(\rho(j)<\rho(i)\). In the second order of §3.3 this
is the last inversion condition of `TwistedWeylStatement`, with the doubled
integral weights divided by two. The statement allows arbitrary complex
parameters satisfying the same real equalities.

The twisted blocks retain all three representation properties. The normalized
family for \(\rho\) is holomorphic at \(t\) and each value there is bijective.
The composite with the pointwise pinned pullback on the source and any
representation equivalence back to the original induction on the target is
also bijective. The existence and Whittaker normalization of a particular
final equivalence are separate from this assertion.

The generalization uses the tempered holomorphy criterion in both directions.
Each inversion difference has real part zero, and the same holds after
permuting the parameters and taking the inverse permutation. Consequently
the normalized cocycle with the inverse can be evaluated at this parameter.
This gives the bijectivity required in the lemma without a dimension
calculation for the Hom space.
