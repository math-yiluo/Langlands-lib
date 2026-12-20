# The relative torus cycle in the absolute scalar

The ratio in [OrbitComparison](OrbitComparison.md) is taken at one
matching base point. This calculation separates its dependence on the
root and torus data. It concerns the comparison in Waldspurger, *À propos
du lemme fondamental pondéré tordu*, §5.4, pp. 154–155, with the inverse
pairing of Mœglin–Waldspurger I.6.3(13).

Write $t=(v,\nu)$ for the pinned representative and $Z$ for the Weil
representative. Let $j$ map the stabilizer into the kernel torus and
$z$ be a locally constant stabilizer cocycle. For a transporter acting
on the left, `PinnedTorus.relative` is

$$t_z=t\,j_*(z)=(v\cdot(j\circ z),\nu).$$

`relative_cycle` multiplies the cocycle equations and the two equations
in degree one, with regularity of the product cochain assumed.
`relative_lc` proves local constancy of its first component from that of
$v$ and $z$.

## Cancellation

Take the hypotheses on the exponential, regularity and tame characters of
[DiagramRootProduct](DiagramRootProduct.md). Write $L$ for `lieProduct`,
$A$ for `leading` and $c_3$ for `typeThreeCorrection`. Suppose that the
Lie character is the restricted pairing character $\chi$ and that the
Lie base value is $L\chi([z])$. By multiplicativity,

$$Q(t,Z)^{-1}=Q(t_z,Z)^{-1}\chi([z]).$$

Substitution in `absolute_eq` and multiplication through by the nonzero
Lie base value give `DiagramTransferRoots.scalar_eq`. In complex numbers
the scalar is

$$A c_3\,\lambda_1(\delta)^{-1}\lambda_Z(\gamma) Q(t_z,Z)^{-1}.$$

The correction from §2 of Waldspurger's errata remains visible here.
The Lie base formula is a hypothesis about the normalization of the Lie
factor, independent of the group value.

## Unramified specialization

`scalar_one` assumes the unramified root hypotheses of `normalization`,
membership in the two distinguished cosets for the extended characters,
and the data of [unramified reciprocity](UnramifiedPairing.md). Assume
$Z$ has trivial cochain on inertia, $\nu$ has trivial valuation and
$v\cdot(j\circ z)$ takes integral values and is trivial on inertia.
Using the indicated Frobenius action and Lang surjectivity,
`PointReciprocity.integral` gives $Q(t_z,Z)=1$. The coset values, $A$
and $c_3$ are each one. Thus the scalar is one under these conditions,
including when cancellation between the separate pairings is needed.

Separately, `lieProduct_unit` proves $L=1$ when the Lie denominators and
active root evaluations are units and the characters are trivial on
units. Each active quotient then has norm one, and each inactive factor
is one by definition. This last result needs no exponential hypothesis.
