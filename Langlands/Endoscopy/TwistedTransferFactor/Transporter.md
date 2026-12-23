# Lifts of twisted transporters

`TransporterStatement` supplies a maximal torus for a strongly regular source point, lifts geometric transporters through the simply connected cover up to the centre, and compares the lifts in the preimage torus. These are the point calculations underlying the source invariant of Kottwitz and Shelstad §5.1.

## Coordinates

Over a field $F$, let $G$ be a group scheme with automorphism $\alpha$, $p\in G(F)$ and $\tau=\operatorname{Int}(p)\alpha$. A `SourceTorus` consists of an [algebraic fundamental group choice](../../GroupScheme/AlgebraicFundamentalGroup.md) with maximal torus $T$ and derived cover $\pi:G_{\rm sc}\to G$, and an endomorphism of $T$ restricting $\tau$. The full fixed subgroup of $\tau$ lies in $T$ on all test schemes. Such data exist if $G$ is connected reductive, $\alpha$ has finite geometric outer order and $p$ has a `RegularModel`. This uses the [enclosing torus](../SimultaneousTransfer/CentralizerTorus.md) and [restriction](../SimultaneousTransfer/TorusRestriction.md) results.

Write $K=\bar F$. The group `BarPoints` uses affine $K$-points, and `Carries` is the equation $h^{-1}\tau(h)=qp^{-1}$. Via the comparison with rational points after base change this is equivalent to $h^{-1}p\alpha(h)=q$.

## Comparing lifts

Every $h\in G(K)$ can be written as $t\pi(g)$ with $t$ in $T(K)$ central in $G$ and $g\in G_{\rm sc}(K)$. Let $t\pi(g)$ and $t'\pi(g')$ both carry $p$ to $q$. For the comparison, $t,t'$ may be arbitrary elements of $T(K)$. Then $g'g^{-1}$ has a unique lift $u$ to the [preimage torus](../TransferFactor/TorusTransporter.md) $T_{\rm sc}$ and
$$
\tau(t'\pi(u)t^{-1})=t'\pi(u)t^{-1}.
$$
Indeed the displayed argument is the quotient of the two transporters, which fixes $p$. This formulation also compares a lift with its Galois conjugate. It concerns the two coordinates before passage to hypercohomology.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §5.1 p. 54 for the simply connected lift and preimage torus in the definition of the source invariant, p. 56 for the decomposition at rational transporters.
