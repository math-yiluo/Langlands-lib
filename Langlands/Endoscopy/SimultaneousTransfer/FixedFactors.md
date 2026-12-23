# A retraction onto the twisted centralizer

For the regular inversion in Mœglin and Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, I.4.9, pp. 91–92, a possible
obstruction is the kernel on first cohomology of the inclusion
$j:Z\to T$ from the full twisted centralizer to an enclosing maximal
torus. The [norm](TorusNorm.md) bounds its exponent. Here is a direct
criterion for the kernel to be trivial, including actions permuting
factors. It is a consequence of representability of the fixed subgroup
and the product universal property over the base field.

Let $f$ be the [restricted twisted adjoint map](TorusRestriction.md) on
$T$. `PreservesFactors` asks for product projections $\pi_i:T\to A$ in
commutative group schemes over the base field, for a common $A$ and a
finite index set. Each $\pi_i f$ must be another projection. In the split
case `preservesFactors_of_split` takes ordinary coordinates in a given
isomorphism with a product of multiplicative groups. The coordinate
inclusions and projections give the product property by summing the
maps into the separate factors.

For each distinct map $a=\pi_i j$ choose an index $c(a)$ with
$\pi_{c(a)}j=a$. Assemble an endomorphism $d$ of $T$ with coordinates

$$ \pi_i d=\pi_{c(\pi_i j)}. $$

Then $dj=j$. Whenever $\pi_i f=\pi_k$, the identity $fj=j$ implies
$\pi_k j=\pi_i j$, so the same coordinate was chosen in positions $i$
and $k$. Hence $fd=d$ by joint injectivity of the projections on maps.
Since $Z$ represents the full fixed subgroup of the twisted adjoint map
in the ambient group, $d$ factors through $j$. Its factor $l:T\to Z$
satisfies $lj=1_Z$ by cancellation in the ambient group. Functoriality
of locally constant first Galois cohomology gives `PreservesFactors.injective`.
This construction requires the product coordinates over the base field.
A decomposition only over an algebraic closure need not give such a
retraction over the base field.
