# Twisted mass with ordinary local orbit labels

Take ordinary local charts $P_v$ with completed Frobenius and a cyclic
product of length $n_v+1$ at each place. Use the restricted product of the
rational centralizer tori with respect to the ambient model levels. Denote
its subgroup of elements in the common character norm kernel at every
place by $U$.

For the cyclic orbit family, let $A$ be a Frobenius centralizer whose
boundary kernel equals the cyclic fixed subgroup. The diagonal extension
of rational points gives the fixed presentation `presentation`. Let $T^0$
and $R$ be the pullbacks of the degree kernel and the principal subgroup.

For a degree cut $D$ and a twist $j$ of degree zero, assume the following.

* The local families satisfy `Standard`. At almost every place the common
  norm kernel lies in the ambient model level.
* The principal Frobenius is bijective. Its ambient counterpart on the
  geometric integral cosets is proved bijective below.
* The kernel of the map on coinvariants, the matching orbit tuples and the
  matching pairs of tuples and accepted degrees are finite.
* $U\le T^0$, the index $[T^0:RU]$ is finite, and $R\cap U$ is finite.

Then `mass` provides a finite set $Z$ such that for every finite
$Z'\supseteq Z$ the twisted fixed groupoid is finite and has mass
$$
 \frac{\#\ker(A.\mathrm{coinvariantMap})\,[T^0:RU]}{\#(R\cap U)}
 \ \#\left(\coprod_{(c,\lambda)}\prod_{v\in Z'} L_v(c_v)\right).
$$
Here $(c,\lambda)$ runs over matching pairs and $L_v$ is the ordinary
local label set at normalization one. The labelled set is finite as well.

## Proof

On the completed ambient group the Frobenius comes from an automorphism
of the completed field and reflects integrality by `completed_integral_iff`.
Both properties pass to the cyclic shift, then give bijectivity on the
restricted product modulo the geometric integral subgroup.

The extension is injective and has the full cyclic fixed subgroup as its
image by `extension_range`. The ordinary compact level comparison `levels`
produces $Z$ and the stabilizer bounds for every enlargement. The image
of $U$ is the product level by `compact_image`. At each local orbit, `label`
identifies its ordinary labels with the corresponding compact quotient.
Applying `DegreeCut.rational_mass` with these identifications gives the
formula.
