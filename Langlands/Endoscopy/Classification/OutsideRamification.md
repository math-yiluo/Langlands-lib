# Exceptional finite places of the lifted blocks

`OutsideRamificationStatement` is a consequence of the local data in
[LateFinite](LateFinite.md). It concerns Arthur, *The Endoscopic Classification
of Representations*, Proposition 7.2.1(ii), p. 397, and Mok, *Endoscopic
classification of representations of quasi-split unitary groups*, Proposition
8.3.1(ii)(b), pp. 236–237. The finite set and the determinant identities
are derived here as statements about those hypotheses.

Fix the simple lifts and their central data `C`. In the ordinary case there
is a finite set of primes of the coefficient field, exactly the union of
the ramification sets of the individual central characters $\omega_j$.
At any prime admitting `Away.Ordinary` data, $\omega_j$ ramifies precisely
when the diagonal entries of the generic parent $j$ include a ramified
quasicharacter $\chi$. In that case the specified exceptional index is $j$,
$\chi$ is tame, and on integral units

$$\chi=\omega_{j,p},\qquad \chi^2=1,\qquad
 (\prod_k\omega_k^{d_k})_p=\chi^{d_j},$$

where $d_j$ is the original Arthur length. For odd special orthogonal
groups $d_j$ must then be even. In particular the total determinant alone
can miss the ramification.

Outside the finite set, `SphericalBlocks` holds for every subgroup carried
to integral units by the supplied reciprocity map. For `Away.Unitary` data
it holds on the given inertia group at every such prime. This condition
asserts existence of representatives of **each GL label** in the localization
of `D.blocks.sum` trivial on inertia and on the Deligne factor. The Arthur
lengths in that sum need not be one. No conclusion about a hyperspecial test,
a base field extension, or an embedding twist is included.
