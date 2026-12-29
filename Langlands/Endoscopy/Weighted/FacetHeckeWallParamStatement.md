# Transport of wall parameters

`WallParamTransportStatement` is an internal consequence sought from the
filtration and wall definitions of `FacetIwahoriHecke`. Its purpose is to
compare the factors in the product defining the parameter of a motion.

Let the residue field be finite and suppose each minimal root has constant
value on the positions. Let a permutation $n$ of the rational toral points
send a wall $H$ to a wall. At one point $v\in H$ suppose given additive
equivalences from the grades at $v$ to those at $n v$, at every depth,
transporting the filtrations as in `Transport.Sends`. Then the wall
parameters agree, $q_{n H}=q_H$. No action of $n$ on individual root
coordinates is assumed.
