# Restriction of the orders of extremal vectors

`RootOrdersStatement` isolates the order comparison in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.3 (1)–(2),
pp. 189–191. The symmetric factors and the normalized vectors come from
Arthur, *The local behaviour of weighted orbital integrals*, §3 (3.4),
(3.8) and Corollary 4.3. The statement concerns a common generic vector.
The existence of such vectors in a group comparison, including the choice
of a common orbit point where both specializations are nonzero, is a
separate geometric condition.

## Two normalizations

Let $F$ be a nonarchimedean local field of characteristic zero. Work on a
split torus $(F^\times)^I$. Use finite sets $J,K$, a map $q:K\to J$ and
primitive characters $α_j$ with no two integral multiples of each other.
Primitivity means admitting an integral cocharacter pairing to one.
For positive integers $m_j$ and natural numbers $d_j$ write
$$
 Q_{α,m,d}(a)=\prod_{j\in J}(α_j(a)^{m_j}-α_j(a)^{-m_j})^{d_j}.
$$
The second product uses $α\circ q$ with positive powers $n_k$ and orders
$e_k$. In particular the second list may contain several characters above
the same wall. The powers allow the indivisible roots themselves to be
nonprimitive in the character lattice.

`CommonOrbitVector` asks for a vector $v$ on the torus, with coordinates
in $F$, and continuous vector functions $f,g$ both nonzero at one. On a
dense subset near one they satisfy
$$
 f=Q_{α,m,d}v,\qquad g=Q_{α\circ q,n,e}v.
$$
Only these generic values of $v$ matter. Then
$d_j=\sum_{q(k)=j}e_k$ for each $j$. In the second assertion, $x_j,y_k$
are vectors in a real module, representing the original and projected
order vectors. Suppose a separating family of real linear forms gives
natural orders by evaluation on $x,y$, with `CommonOrbitVector` for each
form separately. Then $x_j=\sum_{q(k)=j} y_k$.

## Reason for the comparison

The cofactor in $z^m-z^{-m}=(z-z^{-1})C_m(z)$ is continuous near one
and $C_m(1)=m\ne0$. This argument includes the case where the residue
characteristic divides $m$. For one direction, cancel the smaller of
the two orders in the cross multiplication of the vector identities away
from the wall. The identity extends by continuity. A cocharacter pairing
to one retracts the torus onto that wall. The other characters restrict
nontrivially there, so points avoiding all other walls occur arbitrarily
close to one. At such a point a strict inequality of orders would force
one of the two vector functions to vanish arbitrarily close to one.
This contradicts continuity and the nonzero specializations. The vector
identity follows by applying the separating forms to the difference.
