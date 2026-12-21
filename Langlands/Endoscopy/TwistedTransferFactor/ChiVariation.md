# Reduction of χ-independence to comparison on the endpoint tori

`ChiVariationStatement` gives a sufficient criterion for independence of both corrected relative products and of their absolute solution sets. Given the comparison of dual cycles up to a boundary and the torus character and naturality laws below, it computes the changes of the second and third terms. It also computes the square that obstructs invariance with the 1999 exponents.

## Comparison inputs

For every match $x$, `ChiChange` gives [restricted root data](RestrictedRoots.md) with two systems $\chi,\chi'$ of χ-data, a selection of orbits and lifts of norm values. Let $M_x$ denote `ChiChange.multiplier`, the product of the quotients $\chi'_\alpha(t)/\chi_\alpha(t)$ raised to the norm exponents $e_\alpha$. The splitting term remains fixed.

Consider the geometric and dual cycles $V,A$ of the [third term](Absolute.md) for a pair $(x,y)$. At each endpoint, `Endpoint` specifies maps of [complexes](../Principal/TorusComplex.md) projecting to the point complex $[1\to T]$ and mapping the parameter complex $[\widehat T\to 1]$ into the dual complex. The two supplied pairings are adjoint for these maps. Here $T$ and $\widehat T$ are represented by commutative groups with actions. The projected geometric point has the specified root norm values. Each selected orbit has a continuous Weil cocycle $c_\alpha$ with the following character law on fixed points $d$ and every orbit lift $t$ of the norm of $d$.

$$
 \langle (1,d),(c_\alpha,1)\rangle=\chi'_\alpha(t)/\chi_\alpha(t).
$$

The direction of the character quotient uses the sign correction. The parameters are indexed after combining the contributions of the two admissible embeddings. `Endpoint.total` is the product of $(c_\alpha,1)^{e_\alpha}$. Write $C_x,C_y$ for the images of these products in the dual complex. For the new dual cycle $A'$, `ParameterChange` supplies $u$ satisfying

$$
 A' C_y=A C_x\,\partial u.
$$

Both $A'C_y$ and $AC_x$ must be cycles since the general complexes can impose extra regularity on cochains. `ParameterChange.result` replaces $A$ by $A'$ while keeping $V$ and the pairing fixed.

## Consequences

The new second term divided by the old second term at $x$ is $M_x$. The corresponding ratio for the direct third term at $(x,y)$ is $M_x/M_y$. Thus the two changes cancel in both corrected products, including after restoring a common discriminant function. An absolute solution for one choice solves exactly the same quotient equations for the other.

With the uncorrected exponents, the product of II and III acquires $(M_x/M_y)^2$. `uncorrected` allows arbitrary fixed nonzero remaining terms, in particular the old first term and the discriminant ratio. Invariance for that change is equivalent to the squares being one at every pair.

This is a reduction of the χ-data calculation. The comparison of representatives, the character laws for the orbit parameters and the adjointness of the pairings are hypotheses. The statement neither derives them for the canonical admissible embeddings nor exhibits a nontrivial square in an endoscopic example.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 pp. 37–40 for the two cycles and §4.6 pp. 47–49 for the change (4.6.3) via a quotient of cocycles and the signed orbits. The assertion of cancellation there for the original exponents is superseded by the correction.
- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §§5.2–5.4 pp. 13–14 for the pairing conventions, the failure of χ-data cancellation and the corrected products including (5.4.1).
