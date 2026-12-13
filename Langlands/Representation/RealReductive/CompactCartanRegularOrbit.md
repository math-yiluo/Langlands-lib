# The Weyl orbit of a regular compact Cartan parameter

For a compact Cartan subalgebra and a regular parameter $\lambda$,
`injective_cartanSliceForm_orbit` proves that distinct elements of the
root reflection group of the complex Cartan slice give distinct translates
of `cartanSliceForm` applied to $\lambda$.
`regularCartanOrbitEmbedding` packages this map as an embedding into the
complex dual of the slice.

This is a specialization of `ReflectionRoot.orbit_injective` from
`RegularReflectionOrbit`. The proof transports a nonzero root vector back
through the exponential chart Lie equivalence. Restriction to real Cartan
elements gives a root $\alpha$ of the original Cartan, and complex linear
extension recovers the given slice root.

Write $Y$ for `corootVector` of $\alpha$. The normalized slice coroot is the
transport of $2Y/\alpha(Y)$ in the complexification. Indeed,
`exists_bracket_eq_corootVector` supplies opposite root vectors bracketing
to $Y$. Transporting them and scaling the second by $2/\alpha(Y)$ gives
the desired bracket, and the root takes value two on it. Uniqueness follows
from `ReflectionRoot.root_injective`.

Finally `compactCartanCorootEvaluation_eq_re_normalized` identifies the real
part of $\lambda$ on that normalized coroot with the compact Cartan evaluation.
It is nonzero by regularity and positivity of the root self-pairing, as
required by the orbit criterion.
