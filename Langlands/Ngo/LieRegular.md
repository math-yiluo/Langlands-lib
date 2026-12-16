# The regular open in the Lie scheme

For a split pinning $p$ of $G$ over $k$, the rank $r$ is the rank over
$\mathbf Z$ of the full character lattice of its torus. Let $b$ be a
scheme action on $\mathfrak g$ realizing the adjoint representation on
all affine tests. As in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, Publ. Math. IHÉS 111 (2010), §1.2, p. 10, the regularity condition is
$\dim I_x=r$. Here $I$ is the scheme stabilizer of $b$, the pullback of
the action graph along the diagonal, as in §2.1, p. 29.
`lieRegularSet p b` uses the topological Krull dimension of the fibre of
its projection at each scheme point $x$. This measures the dimension of
the group centralizer even before any smoothness result.

`lieRegular p b` is defined to be the interior of this set so that it
always gives an open subscheme. `lieRegular_subset` and
`lieRegular_eq_of_isOpen` are the elementary interior properties that
justify this convention. `regularCharacteristicMap` restricts a given
morphism to that open by composition with its inclusion.

`Langlands.Ngo.LieRegularStatement` asserts under `GoodCharacteristic`
that the dimension condition is open, that the resulting open is invariant
under the adjoint action, and that the local ring at every nonregular
point has Krull dimension at least three. The last clause is the
codimension bound on the base underlying the extension argument of
Lemma 2.1.1, p. 30. For an affine Lie space the local dimension is the
height of the corresponding prime. The inequality also applies when the
complement is empty, as it is for tori. The module states these results
and does not prove them.
