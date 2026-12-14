# The spherical line bound for the transported level

`kpDiscreteSphericalLine` proves `KPDiscreteSphericalLineStatement`. The proof
uses the commutativity assertion of `kpSphericalPositiveTransfer`, corresponding
to Kazhdan and Patterson, *Towards a generalized Shimura correspondence* (1986),
§3, Theorem 3.3(ii).

## Compression and the center

Write $W=V^K$ for a compact open subgroup $K$, let $P$ be the projection to
$W$ by finite orbit averaging, and put $T_g w=P\pi(g)w$. Suppose the center
acts by $\chi$. If $T_g$ is nonzero and $g^{-1}pg=zq$ with $p,q\in K$ and
$z$ central, averaging gives $T_g=\chi(z)T_g$. Hence $\chi(z)=1$.
`sphericalCosetFunction_exists` now gives the bi-invariant function $\phi_g$
with value one at $g$, supported on $KgZK$ and transforming by $\chi^{-1}$.

For $w\in W$, form the sum of $\phi_g(x)\pi(x)w$ over the supporting cosets
$xKZ$. Compactness and openness give finite support. Applying any linear
functional to the translates of this sum gives the spherical Hecke action on
the corresponding matrix coefficient. Its right invariance implies that the
sum is fixed by $K$, since the algebraic dual separates vectors. Applying $P$
therefore preserves the sum, and each summand projects to $T_g w$ by cancellation
of the central factors. Thus the action represents $T_g$ multiplied by the
positive number of supporting cosets. `sphericalHeckeAction_convolution`
and commutativity give pairwise commutativity of the $T_g$ after cancellation
of these factors. Zero compressions commute automatically.

## The dimension bound

For each nonzero $w\in W$, irreducibility makes the orbit of $w$ span $V$.
Projecting gives a spanning family $T_gw$ in $W$. If $W$ is finite dimensional
and nonzero, every $T_g$ has a complex eigenvector. The compressed translates
of that eigenvector lie in the same eigenspace by commutativity, so $T_g$ acts
by a scalar on $W$. The spanning property then gives dimension one.

For the normalized integral split cover, admissibility gives finite dimension
and `admissibleSchur_centralCharacter` gives $\chi$. A nonzero fixed vector
ensures triviality on the intersection of the center with the level. The
coefficient action gives genuineness, and `kpScalarPowerCharacter` supplies
the compatible linear character for spherical transfer.

Finally the twisted and local cocycles agree pointwise. Their coordinate
identification becomes the identity after this equality, and the topology is
independent of the local splitting by openness of the power map at one. At a
tame finite place the diagonal cocycle formula and the absolute value of the
degree give the hypotheses for transfer. The range formula
`kpFinitePlaceIntegralSplitData_lift_range` identifies the normalized level
with the image of the lifted adelic level, as required.
