# Abelianization of the splitting kernel

`WeilAbelianization.abelianization` proves `WeilAbelianization.Statement`.
It justifies using idèle class characters for the restriction to a splitting
field in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, X.7.5, pp. 1235–1236, after (1). Write $p_E$ for
the projection to the relative Weil group at level $E$ and $H_E$ for
the kernel of the corresponding Galois projection. The convention for
$q_E=\mathrm{toClasses}$ is $i_E q_E=p_E|_{H_E}$ with $i_E$ the idèle
class inclusion. No choice of reciprocity isomorphism enters the proof.

## Lifting and openness

The number field $F$ is countable, hence so is the set of elements of
$\Omega$ algebraic over $F$. Choosing a primitive element of each finite
Galois layer gives an injection into this set. This permits a countable
increasing cofinal sequence of levels. `level_surjective` lifts a given
element at $E$ successively up a cofinal tower by surjectivity of the
transition maps. To define its component at another level, project from
a tower term above that level. Two choices agree by comparison at the
larger of their indices.

By the subspace topology from the product, every open neighbourhood
contains a basic one determined by finitely many levels. Passing to a
common upper bound $L$ of those levels and $E$ gives a cylinder
$p_L^{-1}(V)$ containing the point, with $V$ open. Its image at $E$
is the image of $V$ under the open transition map, by surjectivity of
$p_L$. This proves `level_open`. Exactness identifies $H_E$ with the
preimage of $i_E(C_E)$. Restricting the open surjection to this preimage
and composing with the inverse of $i_E$ gives `classes_open`.

## Commutators and descent

For $L$ above $E$, the image of $H_E$ at level $L$ is precisely the
preimage of $i_E(C_E)$ under the transition map. This follows from
surjectivity and compatibility of the projections. The finite-level
Weil map axiom `ker_eq` identifies the kernel of the transition with
the closure of the commutator of that image. Its commutator is exactly
$p_L([H_E,H_E])$.

If $q_E(x)=1$, take a cylinder as above inside any given neighbourhood
of $x$ in $H_E$, using the relative topology. Then $p_L(x)$ belongs to
the transition kernel, so $V$ meets $p_L([H_E,H_E])$. A lift in the
commutator belongs to the original neighbourhood. Conversely, $C_E$
is abelian and $\ker q_E$ is closed. For closedness one can pull back
the closed kernel of the identity transition at $E$ along the restricted
projection. This proves `classes_kernel`.

A continuous homomorphism into a Hausdorff abelian group kills the
commutator and has closed kernel, hence kills $\ker q_E$. The algebraic
lift along $q_E$ is continuous by the quotient topology and unique by
surjectivity. This is `descend`.
