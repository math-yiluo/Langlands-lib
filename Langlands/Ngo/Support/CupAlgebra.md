# Total proper cohomology as an algebra over the coefficient field

Fix a field $K$ of positive characteristic different from the prime $\ell$.
For a separated finite type $K$-scheme $X$, `compactTotal ℓ X` denotes
$\bigoplus_{i\in\mathbf Z} H^i_c(X,\overline{\mathbf Q}_\ell)$ in the
`compactGroup` convention. A proper morphism induces `compactTotalMap` by
applying `compactMap` degree by degree. For $P$ proper over $K$,
`properTotalEquiv ℓ P` is the additive equivalence to `cupRing ℓ P` obtained
by summing the inverses of `properCupEquiv`.

`CupAlgebraStatement` says that the coefficient map `cupScalar` on $X$
defines an algebra structure over $\overline{\mathbf Q}_\ell$. For a proper
$P$ the following hold.

* With any algebra structure having this coefficient map, the total
  comparison respects scalars. The cup ring with this structure is
  finite-dimensional when $K$ is separably closed.
* For a proper morphism $h:Q\to P$ with $Q$ proper over $K$, the total
  comparison intertwines `compactTotalMap` with `cupPullback`. If $K$ is
  separably closed and $h$ is a finite universal homeomorphism, the latter
  ring map is bijective.

This is a derived step for the total cohomology used in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §7.5, Proposition 7.5.1 (printed
p. 122). The finite-dimensional algebra is needed for the exterior algebra
action argument. The proper comparison transfers the boundedness, degreewise
finiteness and invariance in `Langlands.Ngo.Counting.GeometricCompactStatement`
to the ring of shifted endomorphisms. The comparison uses the same scalars in
every degree by `CupScalarStatement`.
