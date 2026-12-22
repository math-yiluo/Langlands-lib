# Counting the two descriptions of a Levi pair

Arthur's *A stable trace formula I. General expansions*, Lemma 10.2,
pp. 133–134, refers to the proof of Lemma 9.2 in *On the transfer of
distributions. Weighted orbital integrals*, pp. 90–94. The global
coefficient has the extra ratio $k$ of orders of locally trivial kernels.
Global Levi descent gives the same $k$ for the ambient and Levi data.
`LeviRearrangementStatement` treats this common ratio as input and
performs the finite group counts for the contributing elliptic classes.

## Orbit data

Fix a class of pairs $(R',G')$ as in (9.14) of the latter paper, with
associated Levi $R$ of $G^*$. Write $W(R)$ for the relative Weyl group.
`LeviWeylAction` uses the action of $W_0^{G^*}$ on the Levis and the
surjection of the stabilizer of $R$ onto $W(R)$, with kernel $W_0^R$.
The analogous objects for $G'$ carry primes. `MarkedAction` keeps a
point of the acted-on set, even if there are many orbits.

The two descriptions use the following successive choices. Transport
from a representative identifies the choices above other points of an
orbit with the choices above the representative.

* On the left choose a Weyl class of $R'$ in the $\operatorname{Out}_G(G')$
  orbit, then a Levi in its $W'_0$ orbit.
* On the right choose $R$ in the $W_0^{G^*}$ orbit, a datum $R'$ in
  the $W(R)$ orbit, and an extension $G'$ in the $\operatorname{Out}_G(R')$
  orbit.

`OrbitLabels` requires the corresponding identifications of the label
fibres with `Left` and `Right`. The two structural maps of p. 94 are
inputs. The map from $\operatorname{Out}_G(R')$ onto $W(R)_{R'}$ has
kernel $\operatorname{Out}_R(R')$. The map from
$\operatorname{Out}_G(R')_{G'}$ onto $\operatorname{Out}_G(G')_{R'}$
has kernel identified with $W'(R')$. No orbit size or index equality is
assumed. Realizing these actions and maps on particular dual data is
separate from the count.

## Weights and sums

Write $z_G,z_R$ for the positive orders of the fixed dual centre
quotients of $G'$ and $R'$. A left label has weight
$$
 \frac{k}{z_G |\operatorname{Out}_G(G')|}\frac{|W_0^{R'}|}{|W_0^{G'}|}.
$$
A right label has weight
$$
 \frac{|W_0^R|}{|W_0^{G^*}|}\frac{k}{z_R|\operatorname{Out}_R(R')|}
 \frac{z_R}{z_G}.
$$
The last factor is the elliptic extension coefficient. Nonelliptic
extensions, whose coefficient is zero, are omitted. The statement
asserts equality of the weights multiplied by the respective orbit
multiplicities and equality of the resulting sums for a finitely
supported function of the common orbit classes, including finiteness
on both label sets. In the application to (10.6), the class function
is extended by zero on the excluded data and on the full Levi.

The separate change of Weyl group on pp. 134–135 applies to the
contributing Levi classes after vanishing for nonmatching classes.
The last clause compares their two sums given the orbit identifications
and isomorphic relative Weyl groups. Here the class function includes
the inner sum over elliptic data and their distributions. This clause
does not assert the vanishing or the invariance of that inner sum.
