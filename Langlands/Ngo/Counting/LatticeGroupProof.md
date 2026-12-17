# Neutral groups and components of a discrete quotient

`Langlands.Ngo.Counting.latticeGroup` proves the [group comparison](LatticeGroup.md)
using the [orbit comparison](LatticeOrbitProof.md), the results on
[neutral points](../../GroupScheme/FiniteFieldTorsorPoint/NeutralPointsProof.md) and the
[geometric component comparison](../../GroupScheme/FiniteFieldTorsorPoint/PointComponentsProof.md).
Write $f:G(\bar k)\to Q(\bar k)$ for the map on geometric points, $D$ for the
étale subgroup scheme and $L$ for its image on geometric points.

## Translation and the kernel

For left translation the stabilizer projection is an isomorphism. Indeed, the
tautological stabilizer element $d$ satisfies $dx=x$, so cancellation gives
$d=1$. The section $x\mapsto(1,x)$ is therefore an inverse. In particular,
the geometric stabilizers are quasi-compact. Applying `latticeOrbit`
gives étaleness and surjectivity of $q$ and surjectivity of $f$. Taking one
point of the fibre comparison to be the identity gives $\ker f=L$.

## The neutral subgroup over the ground field

The monomorphism $D\to G$ identifies $D(\bar k)$ with $L$, so $L$ is
torsion-free. By `GaloisPoint.neutralPoint`, every point in the image of
$G^0(\bar k)$ has finite order. The two subgroups intersect trivially.
It follows that the étale composite $j:G^0\to G\to Q$ is injective on
$\bar k$-points.

The diagonal of $j$ is an open immersion. Every $\bar k$-point of the
fibre product lies in its image because the two projections agree there.
The fibre product is locally of finite type over $k$. A nonempty complement
would stay nonempty after extension to $\bar k$ and contain a closed point
there, giving a contradiction. Thus the diagonal is an isomorphism and $j$
is a monomorphism. Flatness and local finite presentation make it an open
immersion.

Its image is closed by `isClosed_of_isOpen_of_mul_inv_mem`. To check the
hypothesis, lift two geometric points in the image through the open immersion
and take their quotient upstairs. Now the connected source and the open and
closed immersion give `IdentityComponent.FiniteType.isoOfIsOpenImmersion`.
This is an isomorphism $G^0\simeq Q^0$ over $k$ whose composite with the
inclusion of $Q^0$ is $j$.

## Components and quasi-compactness

Write $N_G,N_Q$ for the images of the neutral geometric points. The triangle
for the isomorphism and its inverse give $f(N_G)=N_Q$. The induced quotient
homomorphism $r$ is onto. Its kernel is the image of
$f^{-1}(N_Q)=N_G\vee\ker f$ in $G(\bar k)/N_G$, hence exactly the image of
$L$. The formula for $r$ on representatives follows from `QuotientGroup.map`.

The first isomorphism theorem identifies finiteness of the target component
group with finite index of that image. The other lattice conditions hold
independently of the index. Torsion-freeness was proved above, and coefficient
change commutes with $D\to G$, so geometric Frobenius carries $L$ onto itself.

`GaloisPoint.pointComponents` gives finiteness when $Q$ is quasi-compact. In the
other direction it identifies the finite quotient by $N_Q$ with the connected
components of $Q_{\bar k}$. The base change of $Q^0$ is quasi-compact by
`GaloisPoint.neutralPoint` and stability under base change. Its inclusion is
open and closed with connected source, so its image is the identity component.
Choose a rational point over $\bar k$ in each component. Translation by this
point takes the identity component onto the chosen component, as seen by
applying the inverse translation to an arbitrary point of it. These finitely
many quasi-compact images cover $Q_{\bar k}$. The surjective projection to
$Q$ then gives quasi-compactness over $k$.
