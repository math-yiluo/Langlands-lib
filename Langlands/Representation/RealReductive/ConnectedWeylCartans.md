# Cartan representatives for integration on a connected group

`IsWeylCartanFamily` requires a finite list of θ-stable Cartan subalgebras
whose norm-one Cartan subgroups are pairwise nonconjugate in ${}^0G$ and
whose regular conjugates cover exactly the regular locus there. This is
the geometric part of the choice of representatives for Weyl integration
in the identity limit argument of Wallach, *Real Reductive Groups I*
(1988), §7.6.6. The construction adapts the finite cover argument of
`ConnectedCartanMomentLocalization`.

For connected $G$, take a finite set of representatives of Cartan
subalgebras and conjugate each to a θ-stable one. Insert the prescribed
θ-stable Cartan, then index by the distinct sets of regular conjugates,
choosing the prescribed Cartan for its own set. Conjugate subgroups give
equal sets, so these representatives are inequivalent. For coverage use
the fixed subalgebra of each regular element, which is Cartan by inner
type and has that element in its Cartan subgroup.

If ${}^0G=G$, every θ-stable Cartan of split rank zero is compact. Its
split part equals the central split Lie subspace, which vanishes by the
split component product theorem since all exponentials belong to
${}^0G$. The compact and split decomposition of each Cartan element
therefore has zero split term. Compact Cartans are conjugate, so when a
compact Cartan is prescribed every other representative has positive
split rank. In the absence of compact Cartans, start from an Engel
Cartan and conjugate it to a θ-stable one. Then every representative has
positive split rank.
