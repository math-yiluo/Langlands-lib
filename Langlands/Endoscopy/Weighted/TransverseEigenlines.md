# Isolating the opposite eigenspaces at a transverse point

For a split pinning with all roots indexed in $D$ let $H$ be the toral
vector with coordinates $Z$. Suppose a nonzero value $d=Z(\alpha_i)$
occurs at exactly one root. Then `LeviCoordinates.root_eigenspace`
identifies the $d$-eigenspace of $\operatorname{ad}(H)$ with the weight
space for $\alpha_i$ in the indicated coordinates.

Indeed, `GeometricLie.toral_bracket` puts each weight space in the
eigenspace of the differential of its character. The zero weight has
eigenvalue zero. Every other nontrivial weight space corresponds to a
root by the pinning. Thus the indicated root space and the sum of all
eigenspaces of eigenvalues different from $d$ span the Lie algebra, by
the split weight decomposition. Independence of eigenspaces forces the
claimed equality.

`ToralPoint.Transverse.isolated` applies the valuation test to the two
opposite roots when all Levi roots are units. Their values have valuation
one, while all other roots have valuation zero. A value of valuation one
is nonzero, so the two opposite values differ when two is nonzero.

Over the separable closure of a local field, `GeometricLie.conjugateLie`
expresses the adjoint action by a Lie equivalence, using `Lie.adjoint_lie`.
More generally, let any Lie equivalence $E$ take $H$ to the extension of
a rational Lie vector and suppose $d$ is rational. By compatibility of
Galois with the bracket, the conjugate of $E(x)$ for $x$ in the indicated
weight space again satisfies the same eigenvalue equation. Pulling back
by $E$ places it in the same weight space, of dimension one by
`finrank_pinnedRootWeightSpace`. It is therefore a scalar multiple of
$E(x)$, with the zero case immediate. This proves
`LeviCoordinates.galois_rootLine` without a rationality requirement on $E$.

`GeometricLie.LinkedLines.of_transverse` applies the argument at both
signs, taking the opposite index by reflection. It transports the double
bracket by $E$ and uses the given primitivity of the transported positive
vector to obtain the linked lines of `LinkedRootDescent`.
