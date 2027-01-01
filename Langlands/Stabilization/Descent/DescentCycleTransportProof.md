# Transport of actual twist cycles

`Langlands.Stabilization.Descent.descentCycleTransport` proves
[`DescentCycleTransportStatement`](DescentCycleTransport.md). Fix a
[realized row](DescentGeometry.md) over a number field and simple vertices
$i,j$ of the second diagram. Suppose that $\sigma$ sends the set of simple
indices of the component of $i$ onto that of $j$. Taking $\sigma=1$ allows
any change of vertex within the same component.

The argument makes explicit a compatibility in C. Mœglin and J.-L.
Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1
(2016), III.6.1. Page 376 gives the scales and elementary types. The proof
on pp. 377–378 chooses a simple factor, its twist cycle and the fields
corresponding to the component and cycle stabilizers. Pages 378–379 give
the diagram cases and use the relative multiplicity. Here we compare any
two [valid cycles](DescentCycles.md) for the same row. Their existence is
a separate assertion.

## Supports and scales

Write $\theta$ for `W.twist` and $g$ for `W.gal σ`. The hypothesis on
component sets gives a bijection of the two sets of simple vertices by
matching their indices after applying $\sigma$ to the first set. For each
vertex $x$ in the first component, `gal_left` gives an integer $m_x$ such
that $g a_x=\theta^{m_x}a_{\sigma x}$ for the chosen ambient lift $a_x$.
Commutation gives

$$
 g\theta^n a_x=\theta^{n+m_x}a_{\sigma x}.
$$

Since $n$ runs through all integers, this identifies the supports in both
directions, even when the shifts vary with $x$.

For the scales, apply Galois equivariance of the [triple](../../Endoscopy/Nonstandard/Triple.md)'s
rational pullback to a root of the second diagram. The root equations give

$$
 b(x)\alpha_{\sigma(\tau x)}=b(\sigma x)\alpha_{\tau(\sigma x)}
$$

in the rational character space of the first diagram. The indices agree by
`gal_match`. The root stays nonzero by injectivity of the map from the
character lattice into its rationalization. Cancelling gives equality of
scales. The vertex bijection therefore identifies each scale fibre. This
preserves the constant case and all the multiplicities and ratios in
[`Profile`](NonstandardBound.md).

## Identifying cycles and factors

The maps `D.roots` and `E.roots` are bijections onto the same set of
[twist sweeps](DescentPartition.md). Matching **equal** root sets gives a
bijection $e$ of their index sets. Equivariance follows from the two `gal`
identities and injectivity of `E.roots`. The mass of each label is the
mass of its root set. To identify the distinguished labels, take the
ambient lift of $j$. This active lift belongs to the reduced system because
its restriction is a generator of the defining lattice. It lies in the
support at $j$, hence in the distinguished sweep of $E$ and in the image
under $g$ of the distinguished sweep of $D$. Uniqueness in the partition
for $E$ gives $e(\sigma\cdot D.R.\mathrm{cycle})=E.R.\mathrm{cycle}$.

For the individual factors we use connectivity in the reduced system.
`resCh_twist` shows that twisting fixes the restricted character, so every
integer twist power preserves membership in this system. Every sweep
therefore lies in it. Conversely, each reduced root occurs in the given
enumeration. Equivariance of that enumeration, applied also to the inverse
Galois element, proves that $g$ preserves reduced membership in both
directions.

The absolute Cartan pairing agrees via `W.index` with the geometric root
datum pairing. Its vanishing is symmetric, and `Twist.pairing_σ` gives
invariance under the twist. The row supplies Galois invariance. Choose a
root $x$ defining `D.factor` by chains of nonzero pairings. Since $g x$
lies in the distinguished sweep of $E$, write $g x=\theta^m z$ with
$z\in E.\mathrm{factor}$. Then $q=\theta^{-m}g$ carries $x$ to $z$.
Both $q$ and its inverse carry the chains to chains, so $q$ takes the
whole first factor onto the second.

## Numerical data and saturation

Since $q$ commutes with $\theta$, the two sets of nonnegative exponents
returning the respective factors are equal. Their descriptions by
divisibility imply equality of the periods. Restricting $q$ to the factors
gives equal root counts and conjugates the first returns. The `order`
identities give the same return order on the two bases without assuming
that $q$ takes one base to the other.

The distinguished masses agree by the matching and Galois invariance.
Cancelling the common positive period in `Reduction.weight` gives equal
host dimensions. Subtracting the common root count gives equal base sizes
$r$. In [the allowed shapes](DescentShape.md), the type $A_r$ dimension
is $r(r+2)$, and parity determines its parameter. Type $D_r$ has dimension
$r(2r-1)$, strictly larger for $r\ge4$. At rank six the dimension $78$ of
$E_6$ differs from both. For $D_4$ the return order separates triality
from the involution. Thus the hosts agree.

Finally, the two totals both equal the mass of the reduced system.
Conjugation by $\sigma$ sends the component stabilizer and the distinguished
cycle stabilizer to their counterparts, using equivariance of $e$ for the
latter. This preserves their relative index `copies` and also reflects
equality of the two subgroups. The distinguished orbit covers the whole
index set on one side exactly when it does so on the other. Together with
the period, host and total equalities these are all the tests in
[`Reduction.Saturated`](DescentStrict.md), for every kind and dimension.
