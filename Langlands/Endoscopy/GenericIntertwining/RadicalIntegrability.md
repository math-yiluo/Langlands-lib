# Absolute convergence under exchange of radical coordinates

`LeviParabolic.HasRadicalExchange K P Q ξ ξ'` says that the two
specified quotient measures admit the coordinates and Jacobians of
`RadicalExchange`. It quantifies over the auxiliary measure spaces and
measures. The coordinate spaces have the universe of the ambient group.
The condition includes the mass normalizations on the intersections with
$K$ and the factorization of the radical measures in `RadicalExchange`.
It is a geometric input to compact adjunction for the same-Levi
integrals in Arthur, *The Endoscopic Classification of Representations*,
§2.3, pp. 82–83.

Fix such a witness in a second-countable locally compact
nonarchimedean group with its Borel structure. Use Borel structures on
the Levi and radicals. The coordinate and group measures are s-finite.
The Levi and target radical measures are left and right invariant, and
the source radical and ambient measures are left invariant.
`lintegral`, `integrable_back` and `forward_pairing` additionally
require that $K$ be open and that both Iwasawa factorizations
$G=P.P\,K=Q.P\,K$ hold. These are separate assumptions on the group
and subgroups. The target factorization enters the unit integral of the
cutoff, and the exchange uses both factorizations.

For a nonnegative measurable function invariant under the common
coordinate and transforming by the prescribed Levi factor $\rho$,
`RadicalExchange.lintegral` equates the two iterated integrals, even
when infinite. Multiply the function by `covariantCutoff`. The
Jacobian ratio cancels its Levi transformation factor. Apply
`LeviInvariantIwasawaExchange.lintegral_exchange` to this invariant
product. On each side, Tonelli's theorem and the product measure
identity separate the common coordinate, on which the cutoff has
integral one. Applying the result to the extended norm and using
measurability gives `integrable_back` for complex functions.

The two pairing lemmas use the same joint integral over $K$ and the
reverse slice. They take $K$ compact and open, the ambient measure
finite on compact sets and a smooth inducing representation with an
invariant positive form. The twist being realized has open kernel.
For `forward_pairing`, a realization
of the forward operator gives pointwise absolute convergence by
`adjointKernel.forward`. Right invariance by an open subgroup makes it
joint by `integrable_coordinates`. The two twists obey
$\overline{\chi(m)}\chi'(m)=1$, so the kernel has the required Levi
transformation law. Use `integrable_back` for convergence in the
reverse coordinates and `integral_exchange_covariant` and Fubini for
the value. For `backward_pairing`, a realization of the reverse
operator gives the same joint integral directly by
`adjointKernel.backward`, `integrable_coordinates` and Fubini.
The backward calculation requires neither Iwasawa factorization and
does not use the twist product identity or ambient left invariance.
Each lemma requires just its own realization. This separation allows
the two convergence regions to be treated independently.
