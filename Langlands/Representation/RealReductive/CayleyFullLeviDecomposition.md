# Fine limits as full-Levi inductions

For a group of inner type with compact Cartan, the central split Lie
subspace vanishes. The split product then gives $G = {}^0G$ even when $G$
is disconnected. The compact Cartan has zero intersection with the minus
part of the Cartan involution. By the construction in
`CartanCuspidalParabolic`, it gives a cuspidal parabolic pair with zero
split part, hence with full Levi. Its zero Levi is therefore the entire
group as well.

`fullLeviCoefficient` transports a Hilbert representation to this zero
Levi by the canonical identification with the group. It preserves unitarity
and, by `isFineLimit_toUnitsEquiv`, fineness. The latter transports the
identity-component constituent and its parameter together.

`hasCayleyDecomposition_of_fineLimits` concerns a unitary normalized
induction already decomposed as a finite orthogonal sum of unitary fine
limits on the ambient group. Assume full real points and a compact Cartan,
and take limit spaces in the same universe as the original coefficient.
Each limit can be written as a normalized induction of its transported
coefficient at exponent zero. The isometric intertwiner is evaluation at
the identity, by `fullLeviInductionEquiv_symm_action` and $G = {}^0G$.
Replacing the summands by these inductions preserves the orthogonal sum
and irreducibility. `CayleyDecompositionLift` converts fine basic data to
the required lattice condition.

In particular, for a connected group of full real points and a prescribed
unitary irreducible discrete series satisfying `HasOnePairWallSeries`,
`hasCayleyDecomposition_of_wallSeries` gives the transformed decomposition
at zero exponent. `CayleyWallDecomposition` supplies both fine limits and
the compact Cartan. The full-Levi argument requires no numerical bound on
the commutant.
