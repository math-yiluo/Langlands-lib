# Exponential bounds on quotients with compact factors

An exponential box consists of the products of a left compact factor, the
image of a closed norm ball under a continuous homomorphism from a
finite-dimensional real normed vector group, and a right compact factor.
Under a proper surjective group homomorphism the inverse images of these
boxes are compact. For a locally compact target group, their volumes with
respect to a left Haar measure at radii \(n+1\) grow at most geometrically
in \(n\). Indeed, each
vector in the ball of radius \(n+1\) is the sum of \(n+1\) copies of a
vector in the unit ball. After lifting the unit-ball factor and the left
factor, the remaining right factor lies over the original right compact
set. The resulting product lies in the \((n+3)\)-rd power of one compact
identity neighborhood. The lemma `exists_measure_set_pow_le` bounds the
volumes of those powers.

Let \(\Lambda\) be a discrete subgroup of a second-countable Hausdorff
topological group with its Borel \(\sigma\)-algebra and a left Haar
measure. For an extended nonnegative real function on the left quotient,
suppose each nonzero value is bounded by a fixed finite constant times a
decaying exponential in the vector norm of a representative of that
coset. The representative lies in the lifted box indexed by the integer
part of this norm. A decay rate chosen to exceed the volume growth rate
makes the lower integral against the discrete quotient measure finite
by `lintegral_lt_top_of_compact_image_bounds`. The criterion allows the
representative and its vector to be chosen pointwise.
